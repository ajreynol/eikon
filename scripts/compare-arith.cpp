// eikon only: the cvc5 side of scripts/compare-arith. It is compiled with
// cvc5's own src/util/integer_gmp_imp.cpp and rational_gmp_imp.cpp from
// deps/cvc5, so that it computes with cvc5's Integer and Rational on GMP. It
// reads cases from standard input and prints one line of results for each;
// examples/compare_arith.rs prints the same for eikon.

#include <cstdint>
#include <cstring>
#include <iostream>
#include <sstream>
#include <stdexcept>
#include <string>
#include <vector>

#include "util/integer.h"
#include "util/rational.h"

using namespace cvc5::internal;

namespace {

std::vector<std::string> split(const std::string& line)
{
  std::vector<std::string> out;
  std::string field;
  std::istringstream in(line);
  while (std::getline(in, field, '\t'))
  {
    out.push_back(field);
  }
  return out;
}

std::string unhex(const std::string& h)
{
  std::string s;
  for (size_t i = 0; i + 1 < h.size(); i += 2)
  {
    s.push_back(static_cast<char>(std::stoi(h.substr(i, 2), nullptr, 16)));
  }
  return s;
}

std::string b(bool v) { return v ? "1" : "0"; }

std::string dbl(double d)
{
  uint64_t bits;
  std::memcpy(&bits, &d, sizeof(bits));
  std::ostringstream o;
  o << std::hex << bits;
  return o.str();
}

void integers(const std::vector<std::string>& f, std::ostream& out)
{
  Integer a(f[1]), c(f[2]);
  uint32_t k = std::stoul(f[3]), l = std::stoul(f[4]);
  const Integer& bb = c;
  std::vector<std::string> r;
  r.push_back((a + bb).toString());
  r.push_back((a - bb).toString());
  r.push_back((a * bb).toString());
  r.push_back((-a).toString());
  r.push_back(a.abs().toString());
  r.push_back(std::to_string(a.sgn()));
  r.push_back(b(a == bb) + b(a < bb) + b(a <= bb) + b(a > bb) + b(a >= bb));
  if (!bb.isZero())
  {
    Integer q, rr;
    Integer::floorQR(q, rr, a, bb);
    r.push_back(q.toString() + "," + rr.toString());
    r.push_back(a.floorDivideQuotient(bb).toString() + ","
                + a.floorDivideRemainder(bb).toString());
    r.push_back(a.ceilingDivideQuotient(bb).toString() + ","
                + a.ceilingDivideRemainder(bb).toString());
    r.push_back(a.euclidianDivideQuotient(bb).toString() + ","
                + a.euclidianDivideRemainder(bb).toString());
  }
  r.push_back(b(bb.divides(a)) + b(a.divides(bb)));
  if (!bb.isZero() && bb.divides(a))
  {
    r.push_back(a.exactQuotient(bb).toString());
  }
  r.push_back(a.gcd(bb).toString());
  r.push_back(a.lcm(bb).toString());
  r.push_back(a.bitwiseAnd(bb).toString());
  r.push_back(a.bitwiseOr(bb).toString());
  r.push_back(a.bitwiseXor(bb).toString());
  r.push_back(a.bitwiseNot().toString());
  {
    Integer g, s, t;
    Integer::extendedGcd(g, s, t, a, bb);
    r.push_back(g.toString() + "," + s.toString() + "," + t.toString());
  }
  if (bb.strictlyPositive())
  {
    r.push_back(a.modAdd(a, bb).toString());
    r.push_back(a.modMultiply(a, bb).toString());
    r.push_back(a.modInverse(bb).toString());
  }
  r.push_back(std::to_string(a.hash()));
  r.push_back(std::to_string(a.length()));
  r.push_back(std::to_string(a.isPow2()));
  r.push_back(b(a.testBit(k)) + b(a.isBitSet(l)));
  r.push_back(a.extractBitRange(k, l).toString());
  r.push_back(a.multiplyByPow2(k).toString());
  r.push_back(a.modByPow2(k).toString());
  r.push_back(a.divByPow2(k).toString());
  r.push_back(a.pow(k % 7).toString());
  r.push_back(std::to_string(a.toUnsignedInt()));
  r.push_back(std::to_string(a.getLong()));
  r.push_back(std::to_string(a.getUnsignedLong()));
  r.push_back(std::to_string(a.getSignedInt()));
  r.push_back(std::to_string(a.getUnsignedInt()));
  r.push_back(b(a.fitsSignedInt()) + b(a.fitsUnsignedInt()));
  r.push_back(a.toString(2));
  r.push_back(a.toString(16));
  r.push_back(a.toString(-16));
  r.push_back(a.toString(36));
  {
    Integer x = a;
    x.setBit(k, true);
    x.setBit(l, false);
    r.push_back(x.toString());
  }
  if (a.sgn() >= 0 && a < Integer(1).multiplyByPow2(k))
  {
    r.push_back(a.oneExtend(k, l % 70).toString());
  }
  r.push_back(b(a.isZero()) + b(a.isOne()) + b(a.isNegativeOne())
              + b(a.strictlyPositive()) + b(a.strictlyNegative()));
  for (size_t i = 0; i < r.size(); ++i)
  {
    out << (i == 0 ? "" : " ") << r[i];
  }
  out << "\n";
}

void rationals(const std::vector<std::string>& f, std::ostream& out)
{
  Rational x{Integer(f[1]), Integer(f[2])};
  Rational y{Integer(f[3]), Integer(f[4])};
  std::vector<std::string> r;
  r.push_back((x + y).toString());
  r.push_back((x - y).toString());
  r.push_back((x * y).toString());
  if (!y.isZero())
  {
    r.push_back((x / y).toString());
  }
  r.push_back((-x).toString());
  r.push_back(std::to_string(x.cmp(y) < 0 ? -1 : x.cmp(y) > 0 ? 1 : 0));
  r.push_back(std::to_string(x.absCmp(y)));
  r.push_back(b(x == y) + b(x < y) + b(x <= y) + b(x > y) + b(x >= y));
  r.push_back(std::to_string(x.sgn()));
  r.push_back(b(x.isIntegral()) + b(x.isZero()) + b(x.isOne())
              + b(x.isNegativeOne()));
  r.push_back(x.floor().toString());
  r.push_back(x.ceiling().toString());
  r.push_back(x.floor_frac().toString());
  r.push_back(x.abs().toString());
  r.push_back(std::to_string(x.hash()));
  r.push_back(std::to_string(x.complexity()));
  if (!x.isZero())
  {
    r.push_back(x.inverse().toString());
  }
  r.push_back(dbl(x.getDouble()));
  r.push_back(x.toString(16));
  r.push_back(x.getNumerator().toString() + "/"
              + x.getDenominator().toString());
  for (size_t i = 0; i < r.size(); ++i)
  {
    out << (i == 0 ? "" : " ") << r[i];
  }
  out << "\n";
}

void parse(const std::vector<std::string>& f, std::ostream& out)
{
  unsigned base = std::stoul(f[1]);
  std::string s = unhex(f[2]);
  std::vector<std::string> r;
  try
  {
    r.push_back(Integer(s, base).toString());
  }
  catch (const std::invalid_argument& e)
  {
    r.push_back(std::string("invalid_argument:") + e.what());
  }
  try
  {
    r.push_back(Rational(s, base).toString());
  }
  catch (const std::invalid_argument& e)
  {
    r.push_back(std::string("invalid_argument:") + e.what());
  }
  try
  {
    r.push_back(Rational::fromDecimal(s).toString());
  }
  catch (const std::invalid_argument& e)
  {
    r.push_back(std::string("invalid_argument:") + e.what());
  }
  for (size_t i = 0; i < r.size(); ++i)
  {
    out << (i == 0 ? "" : "|") << r[i];
  }
  out << "\n";
}

void doubles(const std::vector<std::string>& f, std::ostream& out)
{
  uint64_t bits = std::stoull(f[1], nullptr, 16);
  double d;
  std::memcpy(&d, &bits, sizeof(d));
  std::optional<Rational> q = Rational::fromDouble(d);
  out << (q ? q->toString() : std::string("none")) << "\n";
}

}  // namespace

int main()
{
  std::string line;
  while (std::getline(std::cin, line))
  {
    std::vector<std::string> f = split(line);
    if (f.empty()) continue;
    if (f[0] == "I") integers(f, std::cout);
    else if (f[0] == "Q") rationals(f, std::cout);
    else if (f[0] == "P") parse(f, std::cout);
    else if (f[0] == "D") doubles(f, std::cout);
  }
  return 0;
}
