// The cvc5 side of scripts/compare-nodes: runs a script of node operations
// on cvc5's own NodeManager, linked from the reference build's objects, and
// prints the id of each node it makes. examples/compare_nodes.rs is eikon's
// side. Each line of the script is one operation:
//
//   S <name> <sort>       mkDummySkolem(name, sort); push it
//   B <name> <sort>       mkBoundVar(name, sort); push it
//   C <0|1>               mkConst(bool); push it
//   Z <int>               mkConstInt(Rational(int)); push it
//   Q <num> <den>         mkConstReal(Rational(num, den)); push it
//   N <KIND> <i>...       mkNode(KIND, {live[i], ...}); push it
//   G <i> <0|1>           live[i].getType(check): the type's id, or E if it
//                         throws a TypeCheckingExceptionPrivate
//   Y <i> <0|1>           live[i].getTypeOrNull(check): the type's id, or
//                         null
//   D <i>                 drop live[i] (live[i] = live.back(); pop_back())
//   T F <s> <t>           mkFunctionType(s, t), dropped at once
//   T P <s> <t>           mkPredicateType({s, t}), dropped at once
//   T A <s> <t>           mkArrayType(s, t), dropped at once
//   T S|Q <s>             mkSetType or mkSequenceType(s), dropped at once
//   T N <name>            mkSort(name), dropped at once
//
// A sort is B (booleanType), I (integerType), R (realType), V<w>
// (mkBitVectorType(w)), A<s><t> (mkArrayType(s, t), for one-letter sorts s
// and t) or U (a fresh mkSort()). Each pushing operation prints
// the id of its node, T the id of its type; D prints "-". The script's N may
// name children of any sort, so that the type checker sees ill-typed terms.

#include <iostream>
#include <map>
#include <sstream>
#include <string>
#include <vector>

#include "expr/node.h"
#include "expr/node_manager.h"
#include "expr/skolem_manager.h"
#include "expr/type_node.h"
#include "util/rational.h"

using namespace cvc5::internal;

static TypeNode sortOf(NodeManager& nm, const std::string& s)
{
  switch (s[0])
  {
    case 'B': return nm.booleanType();
    case 'I': return nm.integerType();
    case 'R': return nm.realType();
    case 'V': return nm.mkBitVectorType(std::stoul(s.substr(1)));
    case 'A':
    {
      // in order, as eikon makes them
      TypeNode index = sortOf(nm, s.substr(1, 1));
      TypeNode elem = sortOf(nm, s.substr(2));
      return NodeManager::mkArrayType(index, elem);
    }
    default: return nm.mkSort();
  }
}

static Kind kindOf(const std::string& k)
{
  static const std::map<std::string, Kind> kinds = {
      {"NOT", Kind::NOT},
      {"AND", Kind::AND},
      {"OR", Kind::OR},
      {"XOR", Kind::XOR},
      {"IMPLIES", Kind::IMPLIES},
      {"EQUAL", Kind::EQUAL},
      {"DISTINCT", Kind::DISTINCT},
      {"ITE", Kind::ITE},
      {"ADD", Kind::ADD},
      {"MULT", Kind::MULT},
      {"SUB", Kind::SUB},
      {"NEG", Kind::NEG},
      {"LT", Kind::LT},
      {"LEQ", Kind::LEQ},
      {"BITVECTOR_ADD", Kind::BITVECTOR_ADD},
      {"BITVECTOR_AND", Kind::BITVECTOR_AND},
      {"BITVECTOR_NOT", Kind::BITVECTOR_NOT},
      {"SELECT", Kind::SELECT},
      {"STORE", Kind::STORE},
  };
  return kinds.at(k);
}

int main()
{
  NodeManager nm;
  SkolemManager* sm = nm.getSkolemManager();
  std::vector<Node> live;
  std::string line;
  while (std::getline(std::cin, line))
  {
    std::istringstream in(line);
    std::string op;
    in >> op;
    if (op == "D")
    {
      size_t i;
      in >> i;
      live[i] = live.back();
      live.pop_back();
      std::cout << "-\n";
      continue;
    }
    if (op == "G" || op == "Y")
    {
      size_t i;
      int check;
      in >> i >> check;
      if (op == "Y")
      {
        TypeNode tn = live[i].getTypeOrNull(check != 0);
        if (tn.isNull())
        {
          std::cout << "null\n";
        }
        else
        {
          std::cout << tn.getId() << "\n";
        }
        continue;
      }
      try
      {
        TypeNode tn = live[i].getType(check != 0);
        std::cout << tn.getId() << "\n";
      }
      catch (TypeCheckingExceptionPrivate& e)
      {
        std::cout << "E\n";
      }
      continue;
    }
    if (op == "T")
    {
      std::string t, a, b;
      in >> t >> a >> b;
      TypeNode tn;
      if (t[0] == 'N')
      {
        tn = nm.mkSort(a);
      }
      else
      {
        // The sorts are made in order (C++ leaves the order of arguments'
        // evaluation unspecified; Rust's is left to right).
        TypeNode sa = sortOf(nm, a);
        TypeNode sb = b.empty() ? TypeNode() : sortOf(nm, b);
        switch (t[0])
        {
          case 'F': tn = nm.mkFunctionType(sa, sb); break;
          case 'P': tn = nm.mkPredicateType({sa, sb}); break;
          case 'A': tn = NodeManager::mkArrayType(sa, sb); break;
          case 'S': tn = nm.mkSetType(sa); break;
          default: tn = nm.mkSequenceType(sa); break;
        }
      }
      std::cout << tn.getId() << "\n";
      continue;
    }
    Node n;
    if (op == "S" || op == "B")
    {
      std::string name, sort;
      in >> name >> sort;
      n = op == "S" ? sm->mkDummySkolem(name, sortOf(nm, sort))
                    : NodeManager::mkBoundVar(name, sortOf(nm, sort));
    }
    else if (op == "C")
    {
      int b;
      in >> b;
      n = nm.mkConst(b != 0);
    }
    else if (op == "Z")
    {
      long z;
      in >> z;
      n = nm.mkConstInt(Rational(z));
    }
    else if (op == "Q")
    {
      long num, den;
      in >> num >> den;
      n = nm.mkConstReal(Rational(num, den));
    }
    else
    {
      std::string k;
      in >> k;
      std::vector<Node> children;
      size_t i;
      while (in >> i)
      {
        children.push_back(live[i]);
      }
      n = nm.mkNode(kindOf(k), children);
    }
    std::cout << n.getId() << "\n";
    live.push_back(n);
  }
  return 0;
}
