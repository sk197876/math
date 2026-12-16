(** OpenAI (2026), Lemma 2.5. Constants in the estimate
    for the divided columns of a scaled chart. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals constructive_ereal ereal topology lra ring.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section ScalarFactors.
Variables (R : realType) (A L : R).

(** Source for [aer_scalar_column_factor]: blueprint lt:scalar.
    A bounds the reciprocal of the scaled Jacobian and L
    bounds the radius and the scaled chart data. *)
Definition aer_scalar_column_factor := L * (A * (L + L * (A * L))).

Hypotheses (ap : 0 < A) (ln : 0 <= L).
Local Notation coef := (A * (L + L * (A * L))).

(** Source for [aer_scalar_column_factor_bound]: blueprint lt:scalar. *)
Lemma aer_scalar_column_factor_bound :
  0 <= A*L /\ A*L <= coef /\ 0 <= aer_scalar_column_factor.
Proof.
have al := mulr_ge0 (ltW ap) ln.
have high : A*L <= coef.
  by apply: (ler_wpM2l (ltW ap)); rewrite lerDl (mulr_ge0 ln al).
by split=> //; split=> //; exact (mulr_ge0 ln (le_trans al high)).
Qed.

Variables (c s b : R).
Hypotheses (cp : 0 < c) (sp : 0 < s) (sl : s <= L) (lb : A^-1 <= b).

(** Source for [aer_scalar_factor_divide]: blueprint lt:new-chart-volume.
    Undo multiplication by the scaled volume factor. *)
Lemma aer_scalar_factor_divide (v r : R) :
  0 <= v -> b*v <= r -> v <= A*r.
Proof.
move=> vn le.
have high := ler_wpM2l (ltW ap) (le_trans (ler_wpM2r vn lb) le).
by rewrite mulrA (mulfV (lt0r_neq0 ap)) mul1r in high.
Qed.

(** Source for [aer_scalar_factor_length]: blueprint lt:scalar.
    Retain the radius in the first estimate for use with a
    directional derivative of the scalar test. *)
Lemma aer_scalar_factor_length (v : R) :
  0 <= v -> b*v <= c*(s*L) ->
  v <= c*s*(A*L) /\ v <= c*aer_scalar_column_factor.
Proof.
move=> vn high.
have le : v <= c*s*(A*L).
  by apply: (le_trans (aer_scalar_factor_divide vn high)); rewrite le_eqVlt; apply/orP; left; apply/eqP; ring.
have [al [bd _]] := aer_scalar_column_factor_bound.
split=> //; rewrite -mulrA in le.
exact (le_trans le (ler_wpM2l (ltW cp) (ler_pM (ltW sp) al sl bd))).
Qed.

(** Source for [aer_scalar_factor_direction]: blueprint lt:scalar.
    Use the lower metric bound for a parameter direction
    of length r whose image has length t. *)
Lemma aer_scalar_factor_direction (r t v : R) :
  0 <= r -> s*r <= L * t -> v <= c*s*(A*L) ->
  r*v <= c*aer_scalar_column_factor*t.
Proof.
move=> rn low high.
have [al [bd _]] := aer_scalar_column_factor_bound.
have cmp := ler_pM (mulr_ge0 (ltW sp) rn) al low bd.
apply: (le_trans (ler_wpM2l rn high)).
have eq : r*(c*s*(A*L)) = c*(s*r*(A*L)) by ring.
rewrite eq; apply: (le_trans (ler_wpM2l (ltW cp) cmp)).
by rewrite /aer_scalar_column_factor le_eqVlt; apply/orP; left; apply/eqP; ring.
Qed.

(** Source for [aer_scalar_factor_derivative]: blueprint lt:scalar.
    Bound the two terms in the derivative of the identity
    relating the divided column and the original column. *)
Lemma aer_scalar_factor_derivative (r t v w : R) :
  0 <= r -> s*r <= L * t -> v <= c*s*(A*L) -> 0 <= w ->
  b*w <= c*(s*L*r) + L*r*v -> w <= c*aer_scalar_column_factor*t.
Proof.
move=> rn low high wn diff.
have sum := lerD (lexx (c*(s*L*r))) (ler_wpM2l (mulr_ge0 ln rn) high).
have le := aer_scalar_factor_divide wn (le_trans diff sum).
have [al [bd _]] := aer_scalar_column_factor_bound.
have eq : A*(c*(s*L*r)+L*r*(c*s*(A*L))) = c*(s*r)*coef by ring.
rewrite eq in le.
have cmp := ler_wpM2r (le_trans al bd) (ler_wpM2l (ltW cp) low).
apply: (le_trans le); apply: (le_trans cmp).
by rewrite /aer_scalar_column_factor le_eqVlt; apply/orP; left; apply/eqP; ring.
Qed.
End ScalarFactors.
