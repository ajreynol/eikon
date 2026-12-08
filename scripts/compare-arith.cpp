// eikon only: the cvc5 side of scripts/compare-arith. It is compiled with
// cvc5's own src/util/integer_gmp_imp.cpp and rational_gmp_imp.cpp from
// deps/cvc5, so that it computes with cvc5's Integer and Rational on GMP. It
// reads cases from standard input and prints one line of results for each;
// examples/compare_arith.rs prints the same for eikon.
//
// It does the same for cvc5's String, FfSize, FiniteFieldValue, RoundingMode
// and FloatingPointSize, compiled from src/util/{string,finite_field_value,
// roundingmode,floatingpoint_size}.cpp, and from src/util/floatingpoint.cpp
// for the printing of FloatingPointSize. The fields of those lines are
// separated by tabs, which none of them contains.

#include <algorithm>
#include <cstdint>
#include <cstring>
#include <iostream>
#include <sstream>
#include <stdexcept>
#include <string>
#include <vector>

#include "util/finite_field_value.h"
#include "util/floatingpoint.h"
#include "util/floatingpoint_size.h"
#include "util/integer.h"
#include "util/rational.h"
#include "util/roundingmode.h"
#include "util/string.h"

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

// A list of code points, written "-" if empty and otherwise as hexadecimal
// numbers separated by commas.
std::vector<unsigned> codes(const std::string& f)
{
  std::vector<unsigned> v;
  if (f == "-") return v;
  std::istringstream in(f);
  std::string c;
  while (std::getline(in, c, ','))
  {
    v.push_back(static_cast<unsigned>(std::stoul(c, nullptr, 16)));
  }
  return v;
}

template <class V>
std::string showCodes(const V& v)
{
  if (v.empty()) return "-";
  std::ostringstream o;
  for (size_t i = 0; i < v.size(); ++i)
  {
    o << (i == 0 ? "" : ",") << std::hex << static_cast<uint64_t>(v[i]);
  }
  return o.str();
}

// The characters of an exception message, in hexadecimal.
std::string showMessage(const std::string& m)
{
  std::ostringstream o;
  for (char c : m)
  {
    o << std::hex << (static_cast<unsigned>(static_cast<unsigned char>(c)) >> 4)
      << (static_cast<unsigned>(static_cast<unsigned char>(c)) & 15);
  }
  return o.str();
}

template <class T>
std::string show(const T& x)
{
  std::ostringstream o;
  o << x;
  return o.str();
}

void line(const std::vector<std::string>& r, std::ostream& out)
{
  for (size_t i = 0; i < r.size(); ++i)
  {
    out << (i == 0 ? "" : "\t") << r[i];
  }
  out << "\n";
}

std::string showString(const String& t)
{
  strings::StringHashFunction h;
  return t.toString(true) + "|" + t.toString() + "|" + show(t) + "|"
         + std::to_string(t.size()) + "|" + std::to_string(h(t));
}

// String(s, useEscSequences) and its relatives on the bytes of f[2], and
// String::decodeEscapes(s, f[1]).
void escapes(const std::vector<std::string>& f, std::ostream& out)
{
  uint32_t maxCodePoint = std::stoul(f[1]);
  std::string s = unhex(f[2].substr(1));
  std::vector<std::string> r;
  auto attempt = [&](auto mk) {
    try
    {
      r.push_back(showString(mk()));
    }
    catch (const Exception& e)
    {
      r.push_back("exception:" + showMessage(e.getMessage()));
    }
  };
  attempt([&]() { return String(s); });
  attempt([&]() { return String(s, false); });
  attempt([&]() { return String(s, true); });
  attempt([&]() { return String(s.c_str()); });
  attempt([&]() { return String(s.c_str(), true); });
  try
  {
    r.push_back(showCodes(String::decodeEscapes(s, maxCodePoint)));
  }
  catch (const Exception& e)
  {
    r.push_back("exception:" + showMessage(e.getMessage()));
  }
  line(r, out);
}

// The methods of String on x = f[1], y = f[2] and z = f[3].
void stringMethods(const std::vector<std::string>& f, std::ostream& out)
{
  String x(codes(f[1])), y(codes(f[2])), z(codes(f[3]));
  size_t n = std::stoull(f[4]), st = std::stoull(f[5]), i = std::stoull(f[6]),
         j = std::stoull(f[7]);
  std::vector<unsigned> big = codes(f[8]);
  std::vector<unsigned> chars = codes(f[9]);
  std::vector<std::string> r;
  r.push_back(showString(x));
  r.push_back(showString(y));
  r.push_back(b(x.empty()) + b(x.isRepeated()) + b(x.isNumber()));
  if (x.isNumber())
  {
    r.push_back(x.toNumber().toString());
  }
  if (std::find(x.getVec().begin(), x.getVec().end(), '/') == x.getVec().end())
  {
    try
    {
      r.push_back(x.toNumber().toString());
    }
    catch (const std::invalid_argument& e)
    {
      r.push_back(std::string("invalid_argument:") + e.what());
    }
  }
  if (!x.empty())
  {
    r.push_back(std::to_string(x.front()) + "," + std::to_string(x.back()));
  }
  r.push_back(showCodes(x.toU32String()));
  r.push_back(showCodes(x.getVec()));
  r.push_back(showString(x.concat(y)));
  r.push_back(b(x == y) + b(x != y) + b(x < y) + b(x > y) + b(x <= y)
              + b(x >= y));
  r.push_back(b(x.strncmp(y, n)) + b(x.rstrncmp(y, n)) + b(y.strncmp(x, n))
              + b(y.rstrncmp(x, n)));
  r.push_back(b(x.isLeq(y)) + b(y.isLeq(x)));
  {
    int c = 12345;
    bool res = x.tailcmp(y, c);
    r.push_back(b(res) + "," + std::to_string(c));
    c = 12345;
    res = y.tailcmp(x, c);
    r.push_back(b(res) + "," + std::to_string(c));
  }
  r.push_back(std::to_string(x.find(y)) + "," + std::to_string(x.find(y, st))
              + "," + std::to_string(x.rfind(y)) + ","
              + std::to_string(x.rfind(y, st)) + ","
              + std::to_string(x.find(z, st)) + ","
              + std::to_string(x.rfind(z, st)));
  r.push_back(b(x.hasPrefix(y)) + b(x.hasSuffix(y)) + b(y.hasPrefix(x))
              + b(y.hasSuffix(x)));
  r.push_back(showString(x.update(i, z)));
  r.push_back(showString(x.replace(y, z)));
  r.push_back(showString(x.replace(z, y)));
  if (i <= x.size())
  {
    r.push_back(showString(x.substr(i)));
  }
  if (i + j <= x.size())
  {
    r.push_back(showString(x.substr(i, j)));
  }
  if (j <= x.size())
  {
    r.push_back(showString(x.prefix(j)) + "/" + showString(x.suffix(j)));
  }
  r.push_back(std::to_string(x.overlap(y)) + "," + std::to_string(x.roverlap(y))
              + "," + std::to_string(y.overlap(x)) + ","
              + std::to_string(y.roverlap(x)));
  {
    std::u32string u(big.begin(), big.end());
    String w(u);
    r.push_back(showString(w));
    r.push_back(showCodes(w.toU32String()));
  }
  {
    std::string bits;
    for (unsigned c : chars)
    {
      bits += b(String::isDigit(c)) + b(String::isHexDigit(c))
              + b(String::isPrintable(c));
    }
    r.push_back(bits.empty() ? "-" : bits);
  }
  r.push_back(std::to_string(String::maxSize()) + ","
              + std::to_string(String::num_codes()) + ","
              + std::to_string(String::smtlibNumCodes()));
  line(r, out);
}

std::string showFfv(const FiniteFieldValue& v)
{
  FiniteFieldValueHashFunction h;
  return show(v) + "|" + v.toString() + "|" + v.getValue().toString() + "|"
         + v.getFieldSize().toString() + "|" + v.toInteger().toString() + "|"
         + v.toSignedInteger().toString() + "|" + std::to_string(h(v)) + "|"
         + std::to_string(v.hash()) + "|" + b(v.isZero()) + b(v.isOne());
}

std::string compareFfv(const FiniteFieldValue& x, const FiniteFieldValue& y)
{
  return b(x == y) + b(x != y) + b(x < y) + b(x <= y) + b(x > y) + b(x >= y);
}

// Integer::isProbablePrime on f[1], and FfSize and FiniteFieldValue in the
// fields of size f[2] and f[3], on the values f[4] and f[5].
void finiteFields(const std::vector<std::string>& f, std::ostream& out)
{
  Integer c(f[1]), m(f[2]), m2(f[3]), a(f[4]), bb(f[5]);
  std::vector<std::string> r;
  r.push_back(b(c.isProbablePrime()) + b(m.isProbablePrime())
              + b(m2.isProbablePrime()));
  if (m.isProbablePrime() && m2.isProbablePrime())
  {
    FfSize s(m), s2(m2);
    FfSizeHashFunction hs;
    r.push_back(show(s) + "|" + std::to_string(hs(s)) + "|"
                + static_cast<const Integer&>(s).toString() + "|"
                + b(s == s2) + b(s != s2));
    FiniteFieldValue x(a, s), y(bb, s), z(a, s2), zero(s);
    r.push_back(showFfv(x));
    r.push_back(showFfv(y));
    r.push_back(showFfv(z));
    r.push_back(showFfv(zero));
    r.push_back(compareFfv(x, y) + compareFfv(y, x) + compareFfv(x, z)
                + compareFfv(x, x));
    r.push_back(showFfv(x + y));
    r.push_back(showFfv(x - y));
    r.push_back(showFfv(-x));
    r.push_back(showFfv(x * y));
    if (!y.isZero())
    {
      r.push_back(showFfv(x / y));
      r.push_back(showFfv(y.recip()));
    }
    FiniteFieldValue t = x;
    t += y;
    r.push_back(showFfv(t));
    t -= x;
    r.push_back(showFfv(t));
    t *= x;
    r.push_back(showFfv(t));
    if (!y.isZero())
    {
      t /= y;
      r.push_back(showFfv(t));
    }
    r.push_back(showFfv(FiniteFieldValue::mkZero(m)));
    r.push_back(showFfv(FiniteFieldValue::mkOne(m)));
  }
  line(r, out);
}

// RoundingMode: the modes f[1] and f[2], numbered in the order of their
// declaration.
void roundingModes(const std::vector<std::string>& f, std::ostream& out)
{
  static const RoundingMode modes[] = {
      RoundingMode::ROUND_NEAREST_TIES_TO_EVEN,
      RoundingMode::ROUND_TOWARD_POSITIVE,
      RoundingMode::ROUND_TOWARD_NEGATIVE,
      RoundingMode::ROUND_TOWARD_ZERO,
      RoundingMode::ROUND_NEAREST_TIES_TO_AWAY};
  RoundingMode x = modes[std::stoul(f[1])], y = modes[std::stoul(f[2])];
  RoundingModeHashFunction h;
  std::vector<std::string> r;
  r.push_back(show(x) + "|" + std::to_string(h(x)) + "|"
              + std::to_string(static_cast<int>(x)));
  r.push_back(b(x == y) + b(x != y) + b(x < y) + b(x <= y) + b(x > y)
              + b(x >= y));
  RoundingMode d = RoundingMode();
  r.push_back(show(d) + "|" + std::to_string(h(d)));
  r.push_back(std::to_string(CVC5_NUM_ROUNDING_MODES));
  line(r, out);
}

// FloatingPointSize: the formats (f[1], f[2]) and (f[3], f[4]), the
// validity checks on f[5], and ROLL(f[6], f[7]).
void floatingPointSizes(const std::vector<std::string>& f, std::ostream& out)
{
  uint32_t e = std::stoul(f[1]), s = std::stoul(f[2]), e2 = std::stoul(f[3]),
           s2 = std::stoul(f[4]), v = std::stoul(f[5]);
  size_t X = std::stoull(f[6]), N = std::stoull(f[7]);
  FloatingPointSize x(e, s), y(e2, s2);
  FloatingPointSize c(x);
  FloatingPointSizeHashFunction h;
  std::vector<std::string> r;
  r.push_back(show(x) + "|" + show(y));
  r.push_back(std::to_string(h(x)) + "," + std::to_string(h(y)));
  r.push_back(std::to_string(x.exponentWidth()) + ","
              + std::to_string(x.significandWidth()) + ","
              + std::to_string(x.packedWidth()) + ","
              + std::to_string(x.packedExponentWidth()) + ","
              + std::to_string(x.packedSignificandWidth()));
  r.push_back(b(x == y) + b(x == c) + b(c == x));
  y = x;
  r.push_back(b(y == x) + show(y));
  r.push_back(b(validExponentSize(v)) + b(validSignificandSize(v)));
  r.push_back(std::to_string(FloatingPointSizeHashFunction::ROLL(X, N)));
  line(r, out);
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
    else if (f[0] == "E") escapes(f, std::cout);
    else if (f[0] == "S") stringMethods(f, std::cout);
    else if (f[0] == "F") finiteFields(f, std::cout);
    else if (f[0] == "R") roundingModes(f, std::cout);
    else if (f[0] == "W") floatingPointSizes(f, std::cout);
  }
  return 0;
}
