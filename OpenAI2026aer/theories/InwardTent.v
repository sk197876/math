(** OpenAI (2026), Lemma 8.1. A Lipschitz partition on the interior ball. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp
  classical_sets cardinality functions reals constructive_ereal ereal topology lra ring.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section InwardTent.
Variables (R : realType) (X : metricType R).


(** Source for [aer_inward_max_difference]: blueprint eq:in:bulksigned.
    Truncation does not increase oscillation. *)
Lemma aer_inward_max_difference (a x y : R) :
  `|Num.max a x-Num.max a y| <= `|x-y|.
Proof.
case: (leP a x)=> ax; case: (leP a y)=> ay; first exact (lexx _).
- by rewrite !ger0_norm; lra.
- by rewrite !ler0_norm; lra.
by rewrite subrr normr0 normr_ge0.
Qed.

Variable l : R.
Hypothesis lp : 0 < l.

(** Source for [aer_inward_tent]: blueprint eq:in:bulksigned.
    A nonzero value requires strict room in the unit cell.
    On a half ball the value is at least the mesh. *)
Definition aer_inward_tent (z x : X) := Num.max 0 (3* l-4*mdist z x).

Local Notation tent := aer_inward_tent.

(** Source for [aer_inward_tent_nonnegative]: blueprint eq:in:bulksigned. *)
Lemma aer_inward_tent_nonnegative (z x : X) : 0 <= tent z x.
Proof. by rewrite /aer_inward_tent le_max lexx. Qed.

(** Source for [aer_inward_tent_plateau]: blueprint eq:in:bulksigned. *)
Lemma aer_inward_tent_plateau (z x : X) :
  mdist z x <= l/2 -> l <= tent z x.
Proof.
move=> near; rewrite /aer_inward_tent le_max; apply/orP; right; lra.
Qed.

(** Source for [aer_inward_tent_off]: blueprint eq:in:bulksigned. *)
Lemma aer_inward_tent_off (z x : X) :
  3* l/4 <= mdist z x -> tent z x = 0.
Proof. by move=> far; rewrite /aer_inward_tent max_l //; lra. Qed.

(** Source for [aer_inward_tent_difference]: blueprint eq:in:bulksigned.
    Retain the distance to the centre only until applying
    the triangle inequality. *)
Lemma aer_inward_tent_difference (z x y : X) :
  `|tent z x-tent z y| <= 4*mdist x y.
Proof.
apply: (le_trans (aer_inward_max_difference _ _ _)).
have tx := metric_triangle z y x; rewrite (metric_sym y x) in tx.
have ty := metric_triangle z x y.
rewrite ler_norml; apply/andP; split; lra.
Qed.

Variables (k : nat) (z : 'I_k -> X).
Local Notation sum0 x := (\sum_i tent (z i) x).

(** Source for [aer_inward_denominator]: blueprint eq:in:bulksigned.
    Use a lower truncation off the half balls to define all
    partition functions on the whole coordinate space. *)
Definition aer_inward_denominator (x : X) := Num.max l (sum0 x).

Local Notation W := aer_inward_denominator.

(** Source for [aer_inward_piece]: blueprint eq:in:bulksigned. *)
Definition aer_inward_piece (i : 'I_k) (x : X) := tent (z i) x / W x.

Local Notation theta := aer_inward_piece.

(** Source for [aer_inward_denominator_lower]: blueprint eq:in:bulksigned. *)
Lemma aer_inward_denominator_lower (x : X) : l <= W x.
Proof. by rewrite /aer_inward_denominator le_max lexx. Qed.

(** Source for [aer_inward_tent_sum]: blueprint eq:in:bulksigned. *)
Lemma aer_inward_tent_sum i (x : X) : tent (z i) x <= sum0 x.
Proof.
rewrite (bigD1 i) //= lerDl.
by apply: sumr_ge0=> j _; exact: aer_inward_tent_nonnegative.
Qed.

(** Source for [aer_inward_piece_bounds]: blueprint eq:in:bulksigned. *)
Lemma aer_inward_piece_bounds i x : 0 <= theta i x <= 1.
Proof.
have pos := lt_le_trans lp (aer_inward_denominator_lower x).
rewrite /aer_inward_piece (divr_ge0 (aer_inward_tent_nonnegative _ _) (ltW pos))
  /= ler_pdivrMr // mul1r /aer_inward_denominator le_max.
by rewrite aer_inward_tent_sum orbT.
Qed.

(** Source for [aer_inward_piece_off]: blueprint eq:in:bulksigned. *)
Lemma aer_inward_piece_off i x : 3* l/4 <= mdist (z i) x -> theta i x = 0.
Proof. by move=> far; rewrite /aer_inward_piece (aer_inward_tent_off far) mul0r. Qed.

(** Source for [aer_inward_piece_sum]: blueprint eq:in:bulksigned. *)
Theorem aer_inward_piece_sum x :
  (exists i, mdist (z i) x <= l/2) -> \sum_i theta i x = 1.
Proof.
move=> [i close].
have high := le_trans (aer_inward_tent_plateau close) (aer_inward_tent_sum i x).
rewrite /aer_inward_piece -mulr_suml /aer_inward_denominator (max_r high).
by rewrite divff // gt_eqF //; exact (lt_le_trans lp high).
Qed.

Variables (K : R) (hit : 'I_k -> X -> R).
Hypotheses (count : forall x, \sum_i hit i x <= K)
  (hn : forall i x, 0 <= hit i x)
  (active : forall i x, tent (z i) x <> 0 -> 1 <= hit i x).

(** Source for [aer_inward_tent_local]: blueprint eq:in:bulksigned.
    Count a centre only if its tent meets one of the endpoints. *)
Lemma aer_inward_tent_local i x y :
  `|tent (z i) x-tent (z i) y| <= (hit i x+hit i y)*(4*mdist x y).
Proof.
have dn := mulr_ge0 (ler0n R 4) (mdist_ge0 x y).
have nn := addr_ge0 (@hn i x) (@hn i y).
case: (pselect (tent (z i) x = 0 /\ tent (z i) y = 0))=> [[-> ->]|nonzero].
- by rewrite subrr normr0; exact (mulr_ge0 nn dn).
apply: (le_trans (aer_inward_tent_difference _ _ _)); apply: (ler_peMl dn).
case: (pselect (tent (z i) x = 0))=> ex.
- have ne : tent (z i) y <> 0 by move=> ey; apply: nonzero.
  by apply: (le_trans (@active i y ne)); rewrite lerDr; exact: hn.
by apply: (le_trans (@active i x ex)); rewrite lerDl; exact: hn.
Qed.

(** Source for [aer_inward_denominator_difference]: blueprint eq:in:bulksigned.
    The number of tents drops out by the overlap estimate. *)
Lemma aer_inward_denominator_difference x y :
  `|W x-W y| <= 8*K*mdist x y.
Proof.
apply: (le_trans (aer_inward_max_difference _ _ _)).
rewrite -sumrB.
apply: (le_trans (ler_norm_sum _ _ _)).
apply: (le_trans (y := \sum_i (hit i x+hit i y)*(4*mdist x y))).
  by apply: ler_sum=> i _; exact (aer_inward_tent_local i x y).
rewrite -mulr_suml big_split /=.
have le := ler_wpM2r (mulr_ge0 (ler0n R 4) (mdist_ge0 x y)) (lerD (count x) (count y)).
have eqn : (K+K)*(4*mdist x y) = 8*K*mdist x y by ring.
by rewrite eqn in le.
Qed.

(** Source for [aer_inward_piece_difference]: blueprint eq:in:bulksigned.
    Use the bound by one on the quotient at the second point.
    Only one denominator remains. *)
Theorem aer_inward_piece_difference i x y :
  l*`|theta i x-theta i y| <= (4+8*K)*mdist x y.
Proof.
have low := aer_inward_denominator_lower x.
have px := lt_le_trans lp low.
have py := lt_le_trans lp (aer_inward_denominator_lower y).
have [yn cap] := andP (aer_inward_piece_bounds i y).
have eqn : W x * (theta i x-theta i y) =
    tent (z i) x-tent (z i) y + theta i y*(W y-W x).
  have ex : theta i x*W x = tent (z i) x by rewrite /aer_inward_piece divfK ?gt_eqF.
  have ey : theta i y*W y = tent (z i) y by rewrite /aer_inward_piece divfK ?gt_eqF.
  by rewrite -ex -ey; ring.
apply: (le_trans (ler_wpM2r (normr_ge0 _) low)).
rewrite -[W x](gtr0_norm px) -normrM eqn mulrDl.
apply: (le_trans (ler_normD _ _)).
apply: (lerD (aer_inward_tent_difference _ _ _)).
rewrite normrM (ger0_norm yn).
apply: (le_trans (ler_piMl (normr_ge0 _) cap)).
by rewrite metric_sym; exact: aer_inward_denominator_difference.
Qed.
End InwardTent.
