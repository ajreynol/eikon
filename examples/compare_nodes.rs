//! eikon's side of scripts/compare-nodes: runs a script of node operations on
//! eikon's NodeManager and prints the id of each node it makes.
//! scripts/compare-nodes.cpp is cvc5's side, and describes the script.

use std::io::{BufRead, Write};
use std::rc::Rc;

use eikon::base::exception::catch;
use eikon::expr::dtype::DType;
use eikon::expr::dtype_cons::DTypeConstructor;
use eikon::expr::node::TypeCheckingExceptionPrivate;
use eikon::{Kind, Node, NodeManager, Rational, TypeNode};

/// `datatypes`: the datatypes declared so far (D<m>).
fn sortOf(nm: &NodeManager, datatypes: &[TypeNode], s: &str) -> TypeNode {
    match &s[..1] {
        "B" => nm.booleanType(),
        "I" => nm.integerType(),
        "R" => nm.realType(),
        "V" => nm.mkBitVectorType(s[1..].parse().unwrap()),
        "A" => {
            let index = sortOf(nm, datatypes, &s[1..2]);
            let elem = sortOf(nm, datatypes, &s[2..]);
            NodeManager::mkArrayType(&index, &elem)
        }
        "P" => {
            let first = sortOf(nm, datatypes, &s[1..2]);
            let second = sortOf(nm, datatypes, &s[2..]);
            nm.mkTupleType(&[first, second])
        }
        "D" => datatypes[s[1..].parse::<usize>().unwrap()].clone(),
        _ => nm.mkSort(),
    }
}

fn kindOf(k: &str) -> Kind {
    match k {
        "NOT" => Kind::NOT,
        "AND" => Kind::AND,
        "OR" => Kind::OR,
        "XOR" => Kind::XOR,
        "IMPLIES" => Kind::IMPLIES,
        "EQUAL" => Kind::EQUAL,
        "DISTINCT" => Kind::DISTINCT,
        "ITE" => Kind::ITE,
        "ADD" => Kind::ADD,
        "MULT" => Kind::MULT,
        "SUB" => Kind::SUB,
        "NEG" => Kind::NEG,
        "LT" => Kind::LT,
        "LEQ" => Kind::LEQ,
        "BITVECTOR_ADD" => Kind::BITVECTOR_ADD,
        "BITVECTOR_AND" => Kind::BITVECTOR_AND,
        "BITVECTOR_NOT" => Kind::BITVECTOR_NOT,
        "SELECT" => Kind::SELECT,
        "STORE" => Kind::STORE,
        "APPLY_CONSTRUCTOR" => Kind::APPLY_CONSTRUCTOR,
        "APPLY_SELECTOR" => Kind::APPLY_SELECTOR,
        "APPLY_TESTER" => Kind::APPLY_TESTER,
        _ => panic!("unknown kind {k}"),
    }
}

fn main() {
    let nm = NodeManager::new();
    let sm = nm.getSkolemManager();
    let mut live: Vec<Node> = Vec::new();
    let mut datatypes: Vec<TypeNode> = Vec::new();
    let stdout = std::io::stdout();
    let mut out = std::io::BufWriter::new(stdout.lock());
    for line in std::io::stdin().lock().lines() {
        let line = line.unwrap();
        let f: Vec<&str> = line.split_whitespace().collect();
        if f[0] == "D" {
            let i: usize = f[1].parse().unwrap();
            // live[i] = live.back(); live.pop_back();
            let back = live.pop().unwrap();
            if i < live.len() {
                live[i] = back;
            }
            writeln!(out, "-").unwrap();
            continue;
        }
        if f[0] == "G" || f[0] == "Y" {
            let n = &live[f[1].parse::<usize>().unwrap()];
            let check = Some(f[2] != "0");
            if f[0] == "Y" {
                let tn = n.getTypeOrNull(check);
                if tn.isNull() {
                    writeln!(out, "null").unwrap();
                } else {
                    writeln!(out, "{}", tn.getId()).unwrap();
                }
                continue;
            }
            match catch(|| n.getType(check)) {
                Ok(tn) => writeln!(out, "{}", tn.getId()).unwrap(),
                Err(e) => {
                    assert!(e.is::<TypeCheckingExceptionPrivate>(), "{}", e.what());
                    writeln!(out, "E").unwrap();
                }
            }
            continue;
        }
        if f[0] == "K" {
            let n = &live[f[1].parse::<usize>().unwrap()];
            writeln!(out, "{}", if n.isConst() { "t" } else { "f" }).unwrap();
            continue;
        }
        if f[0] == "DT" {
            let mut w = f[1..].iter();
            let mut word = || *w.next().unwrap();
            let n: usize = word().parse().unwrap();
            // (name, [(constructor, [(selector, sort)])])
            type Spec<'a> = (&'a str, Vec<(&'a str, Vec<(&'a str, &'a str)>)>);
            let mut specs: Vec<Spec> = Vec::new();
            for _ in 0..n {
                let name = word();
                let c: usize = word().parse().unwrap();
                let mut ctors = Vec::new();
                for _ in 0..c {
                    let cname = word();
                    let a: usize = word().parse().unwrap();
                    let args = (0..a).map(|_| (word(), word())).collect();
                    ctors.push((cname, args));
                }
                specs.push((name, ctors));
            }
            let unresolved: Vec<TypeNode> = specs
                .iter()
                .map(|(name, _)| nm.mkUnresolvedDatatypeSort(name, None))
                .collect();
            let mut dts: Vec<DType> = Vec::new();
            for (k, (name, ctors)) in specs.iter().enumerate() {
                let dt = DType::new(*name, None);
                for (cname, args) in ctors {
                    let c = Rc::new(DTypeConstructor::new(*cname, None));
                    for (sname, sort) in args {
                        if !sort.starts_with('@') {
                            c.addArg(*sname, &sortOf(&nm, &datatypes, sort));
                        } else if sort[1..].parse::<usize>().unwrap() == k {
                            c.addArgSelf(*sname);
                        } else {
                            c.addArg(*sname, &unresolved[sort[1..].parse::<usize>().unwrap()]);
                        }
                    }
                    dt.addConstructor(c);
                }
                dts.push(dt);
            }
            let types = nm.mkMutualDatatypeTypes(&dts);
            let ids: Vec<String> = types.iter().map(|t| t.getId().to_string()).collect();
            writeln!(out, "{}", ids.join(" ")).unwrap();
            datatypes.extend(types);
            continue;
        }
        if f[0] == "T" {
            let sortOf = |s| sortOf(&nm, &datatypes, s);
            let tn = match f[1] {
                "F" => nm.mkFunctionType(&sortOf(f[2]), &sortOf(f[3])),
                "P" => nm.mkPredicateType(&[sortOf(f[2]), sortOf(f[3])]),
                "A" => NodeManager::mkArrayType(&sortOf(f[2]), &sortOf(f[3])),
                "S" => nm.mkSetType(&sortOf(f[2])),
                "Q" => nm.mkSequenceType(&sortOf(f[2])),
                _ => nm.mkSort_name(f[2], None),
            };
            writeln!(out, "{}", tn.getId()).unwrap();
            continue;
        }
        let n = match f[0] {
            "S" => sm.mkDummySkolem(f[1], &sortOf(&nm, &datatypes, f[2]), None),
            "B" => NodeManager::mkBoundVar(f[1], &sortOf(&nm, &datatypes, f[2])),
            "O" => {
                let dt = sortOf(&nm, &datatypes, f[2]).getDType();
                let c = dt.index(f[3].parse().unwrap());
                match f[1] {
                    "C" => c.getConstructor(),
                    "T" => c.getTester(),
                    _ => c.getSelector(f[4].parse().unwrap()),
                }
            }
            "C" => nm.mkConst(&(f[1] != "0")),
            "Z" => nm.mkConstInt(&Rational::from(f[1].parse::<i64>().unwrap())),
            "Q" => nm.mkConstReal(&Rational::new_frac(
                f[1].parse::<i64>().unwrap(),
                f[2].parse::<i64>().unwrap(),
            )),
            _ => {
                let children: Vec<Node> = f[2..]
                    .iter()
                    .map(|i| live[i.parse::<usize>().unwrap()].clone())
                    .collect();
                nm.mkNode(kindOf(f[1]), &children)
            }
        };
        writeln!(out, "{}", n.getId()).unwrap();
        live.push(n);
    }
}
