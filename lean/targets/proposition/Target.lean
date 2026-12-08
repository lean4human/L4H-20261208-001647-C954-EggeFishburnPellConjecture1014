import Mathlib.Data.List.GetD
import Mathlib.Data.List.Range
import Mathlib.Data.Set.Card

/-- The Fishburn restriction on one-line words, with zero-based positions. -/
def EggeFishburnTenFourteen.isFishburn (word : List ℕ) : Prop :=
  ∀ i j, i + 1 < j → j < word.length →
    ¬ (word.getD i 0 = word.getD j 0 + 1 ∧ word.getD j 0 + 1 < word.getD (i + 1) 0)

/-- A classical occurrence chooses a subsequence by substituting increasing
values for the consecutive ranks of the pattern. -/
def EggeFishburnTenFourteen.occurs (pattern word : List ℕ) : Prop :=
  let ranks := pattern.foldr max 0
  ∃ values : ℕ → ℕ,
    (∀ r, 1 ≤ r → r < ranks → values r < values (r + 1)) ∧
    (∀ r, 1 ≤ r → r ≤ ranks → values r ∈ word) ∧
    (pattern.map values).Sublist word

/-- Fishburn permutations of 1 through n avoiding 321 and the given pattern. -/
def EggeFishburnTenFourteen.fishburnAvoiders (n : ℕ) (pattern : List ℕ) : Set (List ℕ) :=
  {word | word.Perm (List.range' 1 n) ∧ EggeFishburnTenFourteen.isFishburn word ∧
    ¬ EggeFishburnTenFourteen.occurs [3, 2, 1] word ∧ ¬ EggeFishburnTenFourteen.occurs pattern word}

/-- Involutions of 1 through n avoiding 3412 and the given pattern.
Subtracting one converts a permutation value into a zero-based position. -/
def EggeFishburnTenFourteen.involutionAvoiders (n : ℕ) (pattern : List ℕ) : Set (List ℕ) :=
  {word | word.Perm (List.range' 1 n) ∧
    (∀ i < n, word.getD (word.getD i 0 - 1) 0 = i + 1) ∧
    ¬ EggeFishburnTenFourteen.occurs [3, 4, 1, 2] word ∧ ¬ EggeFishburnTenFourteen.occurs pattern word}

def EggeFishburnTenFourteen.pell : ℕ → ℕ
  | 0 => 0
  | 1 => 1
  | n + 2 => 2 * EggeFishburnTenFourteen.pell (n + 1) + EggeFishburnTenFourteen.pell n

/-- The two rows of Table 3, in order. -/
def EggeFishburnTenFourteen.table3 : List (List ℕ) :=
  [[3, 4, 2, 1], [4, 3, 1, 2], [3, 2, 5, 4, 1], [5, 2, 1, 4, 3],
   [5, 1, 4, 3, 2], [4, 3, 2, 5, 1], [2, 5, 4, 3, 1], [5, 3, 2, 1, 4],
   [1, 4, 3, 5, 2], [1, 5, 3, 2, 4], [4, 1, 3, 2, 5],
   [2, 4, 3, 1, 5], [2, 1, 5, 3, 4], [2, 3, 1, 5, 4], [2, 1, 4, 5, 3],
   [3, 1, 2, 5, 4], [1, 3, 5, 4, 2], [1, 5, 2, 4, 3], [4, 2, 1, 3, 5],
   [3, 2, 4, 1, 5], [5, 4, 2, 3, 1], [5, 3, 4, 2, 1]]

/-- Egge, arXiv:2208.01484v1, Conjecture 10.14, including its Table 3 corollary. -/
def wishpool_target_prop : Prop :=
  ∀ n : ℕ, 1 ≤ n →
    let a := (EggeFishburnTenFourteen.fishburnAvoiders n [3, 1, 4, 5, 2]).ncard
    let b := (EggeFishburnTenFourteen.fishburnAvoiders n [3, 1, 5, 2, 4]).ncard
    let c := (EggeFishburnTenFourteen.fishburnAvoiders n [4, 1, 5, 2, 3]).ncard
    let q := (EggeFishburnTenFourteen.pell n + EggeFishburnTenFourteen.pell (n - 1) + 1) / 2
    a = b ∧ b = c ∧ c = q ∧
      ∀ pattern ∈ EggeFishburnTenFourteen.table3,
        (EggeFishburnTenFourteen.involutionAvoiders n pattern).ncard = a
