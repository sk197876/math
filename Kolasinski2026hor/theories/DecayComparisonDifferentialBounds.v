(** MK2, Lemma 9.13, eq:tilde-v-bounds. Apply the two product
    rules to the cutoff extension on the open ball of radius
    4s and use its local vanishing off its closed support. *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets reals lra.
From Federer Require Import TensorUP Hom GrassmannAbbreviations EuclideanInnerProduct
  InnerNorm InnerNormInequalities HilbertFormCompactness RealNormUP NormDifferentialUP
  NormRegularity NormDifferentialLocal NormDifferentialArithmetic NormDifferentialDirectional NormDifferentialLinear
  ProductInnerDifferential EuclideanHomOperator HomSpaceTopology.
From MK2 Require Import ReachDerivativeFields DecayComparisonCutoff
  DecayComparisonProductRule DecayComparisonProductBounds.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section DecayComparisonDifferentialBounds.
Variables (R : realType) (k l : nat).
Local Notation E d := (R_n R d).
Local Notation hP d := (@euclidean_inner_productP R d).
Local Notation N d := (inner_norm (hP d)).
Local Notation hN d := (inner_norm_real_norm (hP d)).
Local Notation abs := (fun x : R^o => `|x|).
Local Notation hAbs := (@scalar_absolute_value_norm R).
Local Notation J := (Hom (E k) (E l)).
Local Notation NJ := (@euclidean_operator_norm R k l).
Local Notation hNJ := (@euclidean_operator_norm_is_norm R k l).
Variables (s cp c1 c2 L : R).
Local Notation cstar := ((1+c1+c2)*(3+cp)).
Local Notation A := [set x : E k | N k x < 4*s].
Local Notation K := [set x : E k | N k x <= (7/4)*s].
Variables (chi : E k -> R^o) (v : E k -> E l).
Local Notation u := (fun x => chi (s^-1 *: x)).
Local Notation F := (@mk2_9_11_comparison_cutoff R k l s chi v).
Variables (C : E k -> Hom (E k) R^o) (V : E k -> J).
Variables (C2 : E k -> E k -> Hom (E k) R^o) (V2 : E k -> E k -> J).

Lemma mk2_9_13_comparison_evaluation_differential (B : set (E k))
    (D : E k -> J) x (D2 : Hom (E k) J) a :
  has_norm_differential (N k) NJ B D x D2 ->
  exists F2 : J, has_norm_differential (N k) (N l) B (fun y => D y a) x F2 /\
    forall b, F2 b = D2 b a.
Proof.
move=> diff.
pose ev := @HomMap R J (E l) (fun T => T a) (introT (asboolP _) (hom_eval_linear a)).
have bounded : norm_bounded_linear NJ (N l) ev.
  exists (N k a); split; first exact: inner_norm_nonnegative.
  move=> T; change (N l (T a) <= N k a*NJ T).
  by rewrite mulrC; exact: hom_operator_norm_bound.
exists (hom_comp ev D2); split; last by move=> b; rewrite hom_compE.
exact: (@norm_differential_postcompose_linear R (E k) J (E l) (N k) NJ (N l)
  (hN k) hNJ (hN l) B D x D2 ev bounded diff).
Qed.

Theorem mk2_9_13_comparison_differential_bounds :
  0 < s -> 0 <= cp -> 0 <= c1 -> 0 <= c2 -> 0 <= L -> cstar*L <= 1/16 ->
  norm_class (hN k) (hN l) setT F 2%N ->
  (forall x, ~ K x -> F x = 0) ->
  (forall x, A x -> 0 <= u x <= 1) ->
  (forall x, A x -> has_norm_differential (N k) abs A u x (C x)) ->
  (forall x, A x -> has_norm_differential (N k) (N l) A v x (V x)) ->
  (forall x a, A x -> has_norm_differential (N k) abs A (fun y => C y a) x (C2 x a)) ->
  (forall x a, A x -> has_norm_differential (N k) (N l) A (fun y => V y a) x (V2 x a)) ->
  (forall x, A x -> N l (v x) <= cp*L*s) ->
  (forall x a, A x -> `|C x a| <= (c1/s)*N k a) ->
  (forall x a b, A x -> `|C2 x a b| <= (c2/s^+2)*(N k a*N k b)) ->
  (forall x a, A x -> N l (V x a) <= L*N k a) ->
  (forall x a b, K x -> N l (V2 x a b) <= (L/(32*s))*(N k a*N k b)) ->
  exists D : E k -> J, exists D2 : E k -> Hom (E k) J,
    [ /\ (forall x, has_norm_differential (N k) (N l) setT F x (D x)),
      (forall x, has_norm_differential (N k) NJ setT D x (D2 x)),
      (forall x, N l (F x) <= s/16),
      (forall x a, N l (D x a) <= (cstar*L)*N k a) &
      forall x a b, N l (D2 x a b) <= (cstar*L/s)*(N k a*N k b) ].
Proof.
move=> s0 cp0 c10 c20 L0 small smooth zero range diff_C diff_V diff_C2 diff_V2
  bound_v bound_C bound_C2 bound_V bound_V2.
have [D [smooth_D first_fields]] := @mk2_graph_operator_derivative_field R k l setT F 1%N smooth.
have [D2 [second_fields _]] := @mk2_class_directional_fields R (E k) J (N k) NJ (hN k) hNJ setT D 0%N smooth_D.
have diff_D x := first_fields x I.
have diff_D2 x := second_fields x I.
have inside : K `<=` A.
  move=> x near_x; apply: le_lt_trans near_x _.
  by rewrite (ltr_pM2r s0) ltr_pdivrMr ?ltr0n //; lra.
have agreement x : A x -> F x = u x *: v x.
  move=> near_x; rewrite /mk2_9_11_comparison_cutoff; case: ifP=> // /negP off.
  apply: False_ind; apply: off; apply: lt_trans near_x _.
  by rewrite (ltr_pM2r s0) ltr_nat.
have local_D x : A x -> has_norm_differential (N k) (N l) A
    (fun y => u y *: v y) x (D x).
  move=> Ax.
  apply: (@norm_differential_domain_agreement R (E k) (E l) (N k) (N l) (hN k) A F _ x (D x) agreement).
  exact: (norm_differential_restrict (fun _ _ => I) (norm_differential_interior (diff_V x Ax)) (diff_D x)).
have [Dprod [diff_prod value_prod]] :=
  @mk2_9_13_comparison_product_rule R (E k) (E l) (N k) (N l) (hN k) (hN l) A u v C V diff_C diff_V.
have [Dprod2 [diff_prod2 value_prod2]] :=
  @mk2_9_13_comparison_second_product_rule R (E k) (E l) (N k) (N l) (hN k) (hN l)
    A u v C V D C2 V2 diff_C diff_V local_D diff_C2 diff_V2.
have at_interior x : K x -> [ /\ N l (F x) <= s/16,
    (forall a, N l (D x a) <= (cstar*L)*N k a) &
    forall a b, N l (D2 x a b) <= (cstar*L/s)*(N k a*N k b) ].
  move=> Kx.
  have Ax := inside x Kx.
  have [height first second] := @mk2_9_13_comparison_product_bounds R (E k) (E l)
    (N k) (N l) (hN k) (hN l) s cp c1 c2 L (u x) (v x) (C x) (C2 x) (V x) (V2 x)
    s0 cp0 c10 c20 L0 small (range x Ax) (bound_v x Ax)
    (fun a => bound_C x a Ax) (fun a b => bound_C2 x a b Ax)
    (fun a => bound_V x a Ax) (fun a b => bound_V2 x a b Kx).
  split; first by rewrite agreement.
  - have unique := norm_differential_unique (hN k) (hN l) (local_D x Ax) (diff_prod x Ax).
    by move=> a; rewrite unique value_prod; exact: first.
  - move=> a b.
    have restricted := norm_differential_restrict (fun _ _ => I)
      (norm_differential_interior (diff_V x Ax)) (diff_D2 x).
    have [G [has_G value_G]] := mk2_9_13_comparison_evaluation_differential b restricted.
    have unique := norm_differential_unique (hN k) (hN l) has_G (diff_prod2 x b Ax).
    by rewrite -(value_G a) unique value_prod2 [N k a*N k b]mulrC; exact: second.
have off_support x : ~ K x -> F x = 0 /\ D x = 0 /\ D2 x = 0.
  pose B := [set y : E k | (7/4)*s < N k y].
  have B_interior y : B y -> norm_domain_interior (N k) B y.
    move=> By.
    have pos : 0 < N k y-(7/4)*s by rewrite subr_gt0.
    exists (N k y-(7/4)*s); split=> // z nz.
    have tri := inner_norm_triangle (hP k) (y+z) (-z).
    rewrite addrK inner_normN in tri.
    by change (is_true ((7/4)*s < N k (y+z))); lra.
  have off_B y : B y -> ~ K y.
    by move=> By; apply/negP; rewrite -ltNge.
  have constant_D y : B y -> D y = 0.
    move=> By.
    have d := norm_differential_restrict (fun _ _ => I) (B_interior y By) (diff_D y).
    have c := @norm_differential_constant R (E k) (E l) (N k) (N l) (hN k) (hN l) B y 0 (B_interior y By).
    have e := @norm_differential_domain_agreement R (E k) (E l) (N k) (N l) (hN k) B F (fun _ => 0) y (D y)
      (fun z Bz => zero z (off_B z Bz)) d.
    exact (@norm_differential_unique R (E k) (E l) (N k) (N l) (hN k) (hN l)
      B (fun _ => 0) y (D y) 0 e c).
  move=> off_K.
  have Bx : B x by rewrite /B /= ltNge; exact/negP.
  split; first exact: zero.
  split; first exact: constant_D.
  have d := norm_differential_restrict (fun _ _ => I) (B_interior x Bx) (diff_D2 x).
  have c := @norm_differential_constant R (E k) J (N k) NJ (hN k) hNJ B x 0 (B_interior x Bx).
  have e := @norm_differential_domain_agreement R (E k) J (N k) NJ (hN k) B D (fun _ => 0) x (D2 x) constant_D d.
  exact (@norm_differential_unique R (E k) J (N k) NJ (hN k) hNJ
    B (fun _ => 0) x (D2 x) 0 e c).
have one0 : 0 <= (1:R) := ler01.
have three0 : 0 <= (3:R) by rewrite ler0n.
have star0 : 0 <= (cstar*L) :=
  mulr_ge0 (mulr_ge0 (addr_ge0 (addr_ge0 one0 c10) c20) (addr_ge0 three0 cp0)) L0.
have s_inv0 : 0 <= s^-1 by rewrite invr_ge0 (ltW s0).
exists D, D2; split; [exact: diff_D | exact: diff_D2 | | |].
- move=> x; case: (pselect (K x))=> [Kx|out].
  + by have [height _ _] := at_interior x Kx.
  + by rewrite (off_support x out).1 inner_norm0 divr_ge0 ?ltW ?ler0n.
- move=> x a; case: (pselect (K x))=> [Kx|out].
  + by have [_ first _] := at_interior x Kx; exact: first.
  + by rewrite (off_support x out).2.1 hom_zeroE inner_norm0 mulr_ge0 ?inner_norm_nonnegative.
- move=> x a b; case: (pselect (K x))=> [Kx|out].
  + by have [_ _ second] := at_interior x Kx; exact: second.
  + rewrite (off_support x out).2.2 !hom_zeroE inner_norm0.
    exact: mulr_ge0 (divr_ge0 star0 (ltW s0))
      (mulr_ge0 (inner_norm_nonnegative (hP k) a) (inner_norm_nonnegative (hP k) b)).
Qed.

End DecayComparisonDifferentialBounds.
