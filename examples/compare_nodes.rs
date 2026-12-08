//! eikon's side of scripts/compare-nodes: runs a script of node operations on
//! eikon's NodeManager and prints the id of each node it makes.
//! scripts/compare-nodes.cpp is cvc5's side, and describes the script.

use std::io::{BufRead, Write};

use eikon::base::exception::catch;
use eikon::expr::node::TypeCheckingExceptionPrivate;
use eikon::{Kind, Node, NodeManager, Rational, TypeNode};

fn sortOf(nm: &NodeManager, s: &str) -> TypeNode {
    match &s[..1] {
        "B" => nm.booleanType(),
        "I" => nm.integerType(),
        "R" => nm.realType(),
        "V" => nm.mkBitVectorType(s[1..].parse().unwrap()),
        "A" => {
            let index = sortOf(nm, &s[1..2]);
            let elem = sortOf(nm, &s[2..]);
            NodeManager::mkArrayType(&index, &elem)
        }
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
        _ => panic!("unknown kind {k}"),
    }
}

fn main() {
    let nm = NodeManager::new();
    let sm = nm.getSkolemManager();
    let mut live: Vec<Node> = Vec::new();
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
        if f[0] == "T" {
            let tn = match f[1] {
                "F" => nm.mkFunctionType(&sortOf(&nm, f[2]), &sortOf(&nm, f[3])),
                "P" => nm.mkPredicateType(&[sortOf(&nm, f[2]), sortOf(&nm, f[3])]),
                "A" => NodeManager::mkArrayType(&sortOf(&nm, f[2]), &sortOf(&nm, f[3])),
                "S" => nm.mkSetType(&sortOf(&nm, f[2])),
                "Q" => nm.mkSequenceType(&sortOf(&nm, f[2])),
                _ => nm.mkSort_name(f[2], None),
            };
            writeln!(out, "{}", tn.getId()).unwrap();
            continue;
        }
        let n = match f[0] {
            "S" => sm.mkDummySkolem(f[1], &sortOf(&nm, f[2]), None),
            "B" => NodeManager::mkBoundVar(f[1], &sortOf(&nm, f[2])),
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
