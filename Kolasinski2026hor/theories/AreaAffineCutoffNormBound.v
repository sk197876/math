(** MK2, Lemma 7.6. Combine the two Poincaré estimates with
    the cutoff product bound at the half-ball radius. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal lra ring.
From Federer Require Import TotalScalarLpUP TotalScalarLpFiniteSeminorm
  FunctionLatticeSeminormUP MeasureUP.
From Menne2013 Require Import InteriorCoordinateLpSum.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section AffineCutoffNormBound.
Variables (R : realType) (T : choiceType) (mu : set T -> \bar R).
Hypothesis hm : is_measure mu.
Variable p : R.
Hypothesis hp : 1 <= p.
Local Notation L := (total_scalar_lp mu p%:E).
Local Notation N := (finite_total_scalar_lp_norm mu p%:E).
Variable m : nat.
Local Notation I := [the finType of 'I_m].

Lemma mk2_7_6_affine_gradient_poincare_sum (len : T -> R) (F : I -> T -> R) C A :
  L len -> (forall i, L (F i)) -> 0 <= C -> 0 <= A ->
  (forall x, `|len x| <= \sum_(i : I) `|F i x|) ->
  (forall i, N (F i) <= C*A) -> N len <= m%:R*C*A.
Proof.
move=> hLen hF hC hA hPoint hNorm.
have [hLP hSum] := @menne_3_6_interior_coordinate_abs_sum R T I mu hm p F hp hF.
have hLe := @finite_total_scalar_lp_norm_order R T mu hm p%:E _ _ hLen hLP.
have hLe' : N len <= N (fun x : T => \sum_(i : I) `|F i x|).
  apply: hLe=> x.
  have h0 : 0 <= \sum_(i : I) `|F i x| by apply: sumr_ge0=> i _; exact: normr_ge0.
  by rewrite (ger0_norm h0); exact: hPoint.
apply: le_trans hLe' (le_trans hSum _).
have e : (\sum_(i : I) C*A) = m%:R*C*A.
  rewrite sumr_const cardT -cardE card_ord -mulr_natl; ring.
rewrite -e.
by apply: ler_sum=> i _; exact (hNorm i).
Qed.

Lemma mk2_7_6_affine_cutoff_entry_bound (r A1 A2 q n : R)
    (dij fi fj u v : R) :
  0 < r -> 0 <= A1 -> 0 <= A2 -> 0 <= q -> 0 <= n ->
  dij <= n -> fi <= q*r*n -> fj <= q*r*n -> u <= m%:R*(q*r)^+2*n ->
  v <= dij+(A1/r)*(fi+fj)+(A2/(r^+2))*u ->
  v <= (1+2*A1*q+A2 * m%:R*q^+2)*n.
Proof.
move=> hr hA1 hA2 hq hn hD hf hg hu hv.
have h1 : 0 <= A1/r by rewrite divr_ge0 ?(ltW hr) ?hA1.
have h2 : 0 <= A2/(r^+2) by rewrite divr_ge0 ?exprn_ge0 ?(ltW hr) ?hA2.
apply: le_trans hv _.
have hLe := lerD (lerD hD (ler_wpM2l h1 (lerD hf hg))) (ler_wpM2l h2 hu).
apply: le_trans hLe _.
have e : n+(A1/r)*(q*r*n+q*r*n)+(A2/(r^+2))*(m%:R*(q*r)^+2*n) =
    (1+2*A1*q+A2 * m%:R*q^+2)*n.
  field; by rewrite ?expf_eq0 ?gt_eqF ?hr.
by rewrite e.
Qed.
End AffineCutoffNormBound.
