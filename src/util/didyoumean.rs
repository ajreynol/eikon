//! Port of src/util/didyoumean.{h,cpp}.
//!
//! did-you-mean style suggestions.
//!
//! ``What do you mean? I don't understand.'' An attempt to be more
//! helpful than that. Similar to one in git.
//!
//! There are no dependencies on cvc5 (except namespace).
//!
//! eikon: the strings are compared byte by byte, as `std::string` compares
//! them, and `tolower` is ASCII's, as in the C locale. `getMatch` with no
//! words returns no match, where cvc5 reads the first element of an empty
//! vector (docs/cvc5-changes.md, "`DidYouMean::getMatch` reads an empty
//! vector").

/// `class DidYouMean`
#[derive(Clone, Debug, Default)]
pub struct DidYouMean {
    d_words: Vec<String>,
}

fn editDistance(a: &str, b: &str) -> u64 {
    // input string: a
    // desired string: b
    let (a, b) = (a.as_bytes(), b.as_bytes());

    const swapCost: u64 = 0;
    const substituteCost: u64 = 2;
    const addCost: u64 = 1;
    const deleteCost: u64 = 2;
    const switchCaseCost: u64 = 0;

    let len1 = a.len();
    let len2 = b.len();

    let mut C: [Vec<u64>; 3] = [vec![0; len2 + 1], vec![0; len2 + 1], vec![0; len2 + 1]];
    //  int C[3][len2+1];             // cost

    for (j, c) in C[0].iter_mut().enumerate() {
        *c = j as u64 * addCost;
    }

    for i in 1..=len1 {
        let cur = i % 3;
        let prv = (i + 2) % 3;
        let pr2 = (i + 1) % 3;

        C[cur][0] = i as u64 * deleteCost;

        for j in 1..=len2 {
            C[cur][j] = 100000000; // INF

            if a[i - 1] == b[j - 1] {
                // match
                C[cur][j] = C[cur][j].min(C[prv][j - 1]);
            } else if a[i - 1].eq_ignore_ascii_case(&b[j - 1]) {
                // switch case
                C[cur][j] = C[cur][j].min(C[prv][j - 1] + switchCaseCost);
            } else {
                // substitute
                C[cur][j] = C[cur][j].min(C[prv][j - 1] + substituteCost);
            }

            // swap
            if i >= 2 && j >= 2 && a[i - 1] == b[j - 2] && a[i - 2] == b[j - 1] {
                C[cur][j] = C[cur][j].min(C[pr2][j - 2] + swapCost);
            }

            // add
            C[cur][j] = C[cur][j].min(C[cur][j - 1] + addCost);

            // delete
            C[cur][j] = C[cur][j].min(C[prv][j] + deleteCost);
        }
    }
    C[len1 % 3][len2]
}

impl DidYouMean {
    pub fn addWord(&mut self, word: &str) {
        self.d_words.push(word.to_string());
    }
    pub fn addWords(&mut self, words: &[String]) {
        self.d_words.extend(words.iter().cloned());
    }

    pub fn getMatch(&mut self, input: &str) -> Vec<String> {
        {
            self.d_words.sort();
            self.d_words.dedup();
        }

        /* Magic numbers */
        const similarityThreshold: u64 = 10;
        const numMatchesThreshold: usize = 10;

        let mut scores: Vec<(u64, String)> = Vec::new();
        let mut ret: Vec<String> = Vec::new();
        for s in &self.d_words {
            if s == input {
                // if input matches AS-IS just return that
                ret.push(s.clone());
                return ret;
            }
            let mut score = 0;
            if !s.as_bytes().starts_with(input.as_bytes()) {
                score = editDistance(input, s) + 1;
            }
            scores.push((score, s.clone()));
        }
        scores.sort();
        // eikon: cvc5 reads `scores.begin()->first` even when there are no
        // words (see the top of this file).
        let Some(&(min_score, _)) = scores.first() else {
            return ret;
        };
        for score in &scores {
            // from here on, matches are not similar enough
            if score.0 > similarityThreshold {
                break;
            }
            // from here on, matches are way worse than the best one
            if score.0 > min_score + 4 {
                break;
            }
            // we already have enough matches
            if ret.len() >= numMatchesThreshold {
                break;
            }
            ret.push(score.1.clone());
        }
        ret
    }

    /// This is provided to make it easier to ensure consistency of
    /// output. Returned string is empty if there are no matches.
    pub fn getMatchAsString(&mut self, input: &str) -> String {
        let matches = self.getMatch(input);
        let mut oss = String::new();
        if !matches.is_empty() {
            oss.push_str("\n\n");
            if matches.len() == 1 {
                oss.push_str("Did you mean this?");
            } else {
                oss.push_str("Did you mean any of these?");
            }
            for m in &matches {
                oss.push_str("\n        ");
                oss.push_str(m);
            }
        }
        oss
    }
}
