(** Federer (1969), 5.2.15, pp. 555–556: the uniform bounds for the
    data A_nu, P_nu and Q_nu of the case q = 2. Let W be a convex
    subset of V on which ||D^p G|| <= alpha_p for p = 1, 2, 3, and let
    E be a set of points x such that psi(x + s t e_i) belongs to W for
    0 <= s <= 1, where psi(x) = [x, f(x), Df(x)] and t = nu^-1. If psi
    satisfies a Hölder condition with constant K along these segments,
    and the difference quotients f_nu are bounded by K1 and satisfy a
    Hölder condition with constant h, then on E
      ||A_nu(x) - A_nu(y)|| <= alpha_3 K |x - y|^delta,
      ||P_nu(x)|| <= alpha_1,
      ||P_nu(x) - P_nu(y)|| <= alpha_2 K |x - y|^delta,
      ||Q_nu(x)|| <= alpha_2 (1 + K1),
      ||Q_nu(x) - Q_nu(y)|| <= (alpha_3 (1 + K1) K + alpha_2 h)
                                 |x - y|^delta,
    and A_nu(x0) is within e of A(x0) when D^2 G stays within e of
    D^2 G(psi(x0)) on W. The Hölder condition of the difference
    quotients follows from the mean value inequality of 3.1.1, p. 211:
    |f_nu(x) - f_nu(y)| <= h_delta(Df) |x - y|^delta. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals constructive_ereal topology lra ring.
From Federer Require Import Hom Bilinear RealNormUP NormMetric InnerProductUP
  InnerNorm InnerNormInequalities InnerMetric HilbertFormCompactness
  ProductInner InnerConvex GrassmannAbbreviations FiniteCoordinates
  EuclideanInnerProduct EuclideanHomInnerCharts NormDifferentialUP
  NormDifferentialLocal NormDifferentialLinear NormDifferentialArithmetic
  NormDifferentialConvexBound NormClassOneUP NormRegularity
  NormClassZeroComposition NormDifferentialAffineLine
  ContinuousMultilinearUP ContinuousMultilinearSealed ContinuousMultilinearNorm
  CoveringFamilyUP
  SymmetricForms SymmetricOperatorNorm CurrentMapDifferential RealPower
  HolderConstant RegularityStatement SegmentAverage DifferenceQuotientBasics
  RegularityQ2Data RegularityJetBounds RegularitySetup
  RegularityHolderTwoLocal.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

(** Source for [regularity_q2_regroup]: the regrouping
    (a - b) - (c - d) = - ((c - a) - (d - b)) in the Hölder bound of
    the difference quotients, Federer 5.2.15, p. 556. *)
Local Lemma regularity_q2_regroup (Z : zmodType) (a b c d : Z) :
  (a - b) - (c - d) = - ((c - a) - (d - b)).
Proof. by rewrite !opprB addrACA [RHS]addrACA [a + d]addrC. Qed.

Section RegularityQ2Quotients.
Variables (R : realType) (m k : nat).
Local Notation X := (R_n R m).
Local Notation Y := (R_n R k).
Local Notation H := (Hom X Y).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation hY := (@euclidean_inner_productP R k).
Local Notation hH := (@euclidean_hom_inner_productP R m k).
Local Notation NX := (inner_norm hX).
Local Notation NY := (inner_norm hY).
Local Notation NH := (inner_norm hH).
Local Notation GX := (inner_norm_real_norm hX).
Local Notation GY := (inner_norm_real_norm hY).
Local Notation T := (inner_metric_space hX).
Local Notation TH := (inner_metric_space hH).
Local Notation D := (@current_map_differential R m k).
Local Notation Bo := (@metric_open_ball R T).
Local Notation e := (@coordinate_basis R m).

(** Source for [regularity_ball_pair_interior]: the set of the points
    z with z and z + v in U(b, rho) is open, Federer 2.8.1, p. 141;
    used for the mean value inequality in 5.2.15, p. 556. *)
Lemma regularity_ball_pair_interior (b : T) (rho : R) (v a : X) :
  Bo b rho a -> Bo b rho (a + v) ->
  norm_domain_interior NX [set z | Bo b rho z /\ Bo b rho (z + v)] a.
Proof.
rewrite !regularity_open_ball_norm /= => ha hav.
exists (Num.min (rho - NX (a - b)) (rho - NX (a + v - b))); split.
  by rewrite lt_min !subr_gt0 ha hav.
move=> h; rewrite lt_min=> /andP [h1 h2].
rewrite /=.
have hT1 := inner_norm_triangle hX (a - b) h.
have hT2 := inner_norm_triangle hX (a + v - b) h.
have e1 : a + h - b = a - b + h by rewrite addrAC.
have e2 : a + h + v - b = a + v - b + h.
  by rewrite -!addrA [h + (v - b)]addrCA [h - b]addrC.
by rewrite e1 e2; split; lra.
Qed.

(** Source for [regularity_difference_quotient_holder]: Federer 5.2.15,
    p. 556, h_delta(f_nu) <= h_delta(Df): with v = y - x, the map
    g(z) = u(z + v) - u(z) has ||Dg(z)|| <= h |v|^delta on the segment
    from x to x + t e_i, and t (u_t(y) - u_t(x)) = g(x + t e_i) - g(x),
    by the mean value inequality of 3.1.1, p. 211. *)
Lemma regularity_difference_quotient_holder (u : X -> Y) (i : 'I_m)
    (b : T) (rho t delta h : R) (x y : X) :
  0 < t -> norm_class GX GY (Bo b rho) u 1%N ->
  is_holder_bound (Bo b rho) (D (Bo b rho) u : T -> TH) delta h ->
  (forall s, 0 <= s <= t -> Bo b rho (x + s *: e i) /\
    Bo b rho (y + s *: e i)) ->
  NY (difference_quotient u i t x - difference_quotient u i t y) <=
    h * real_power (NX (x - y)) delta.
Proof.
move=> ht hu [h0 hh] hseg.
pose v := y - x.
have hxv : x + v = y by rewrite addrC subrK.
pose A := Bo b rho.
pose B := [set z | A z /\ A (z + v)].
pose g := fun z => u (z + v) + (-1) *: u z.
have hF := current_map_differential_class_one_field hu.
pose M := h * real_power (NX v) delta.
have hM : 0 <= M by apply: mulr_ge0=> //; exact: real_power_nonnegative.
pose Sg := [set z : X | exists s, 0 <= s <= t /\ z = x + s *: e i].
have hSg : is_inner_convex Sg.
  move=> z w [s1 [/andP [hs1 hs1'] ->]] [s2 [/andP [hs2 hs2'] ->]] l hl0 hl1.
  exists ((1 - l) * s1 + l * s2); split.
    by apply/andP; split; nra.
  by rewrite !scalerDr !scalerA addrACA -scalerDl subrK scale1r scalerDl.
have hSgB z : Sg z -> B z.
  move=> [s [hs ->]]; have [h1 h2] := hseg s hs; split=> //.
  by rewrite addrAC hxv.
have hDer a : Sg a -> exists L' : Hom X Y,
    has_norm_differential NX NY B g a L' /\
    forall w, NY (L' w) <= M * NX w.
  move=> ha; have [haA havA] := hSgB a ha.
  have hBi : norm_domain_interior NX B a.
    exact: regularity_ball_pair_interior.
  have h1 := difference_quotient_shift_differential hBi
    (fun z (hz : B z) => hz.2) (norm_class_one_differential hF havA).
  have h2 := norm_differential_restrict (fun z (hz : B z) => hz.1) hBi
    (norm_class_one_differential hF haA).
  have h3 := norm_differential_scale GX GY (-1) h2.
  have h4 := norm_differential_add GY h1 h3.
  exists (D A u (a + v) + (-1) *: D A u a); split; first exact: h4.
  move=> w; rewrite scaleN1r.
  apply: le_trans (hilbert_hom_apply_bound _ w) _.
  apply: ler_wpM2r; first exact: inner_norm_nonnegative.
  have hb := hh _ _ havA haA.
  rewrite !inner_metric_distanceE in hb.
  have hv : a + v - a = v by rewrite addrAC subrr add0r.
  by rewrite hv in hb.
have hx0 : Sg x.
  by exists 0; split; [rewrite lexx ltW|rewrite scale0r addr0].
have hxt : Sg (x + t *: e i) by exists t; split; [rewrite lexx ltW|].
have hcv := norm_differential_convex_bound GX GY hSg hM hDer hxt hx0.
have hsub : x + t *: e i - x = t *: e i by rewrite addrC addKr.
rewrite hsub (real_seminorm_scale GX.1)
  regularity_coordinate_basis_norm mulr1 ger0_norm in hcv; last exact: ltW.
have hEq : difference_quotient u i t x - difference_quotient u i t y =
    (- t^-1) *: (g (x + t *: e i) - g x).
  rewrite /difference_quotient /g /= [x + t *: e i + v]addrAC !hxv !scaleN1r.
  by rewrite -scalerBr regularity_q2_regroup scaleNr scalerN.
rewrite hEq (real_seminorm_scale GY.1) normrN ger0_norm ?invr_ge0;
  last exact: ltW.
have hti : 0 <= t^-1 by rewrite invr_ge0 ltW.
apply: le_trans (ler_wpM2l hti hcv) _.
rewrite mulrCA mulVf ?mulr1; last exact: lt0r_neq0.
by rewrite /M /v -opprB inner_normN.
Qed.
End RegularityQ2Quotients.

(** Source for [regularity_q2_mul3]: monotonicity of a product of
    three nonnegative factors, used for the bounds of Federer 5.2.15,
    p. 556. *)
Local Lemma regularity_q2_mul3 (R : realType) (a a' b b' c c' : R) :
  0 <= a -> a <= a' -> 0 <= b -> b <= b' -> 0 <= c -> c <= c' ->
  a * b * c <= a' * b' * c'.
Proof.
move=> ha haa hb hbb hc hcc.
exact: ler_pM (mulr_ge0 ha hb) hc (ler_pM ha hb haa hbb) hcc.
Qed.

Section RegularityQ2DataBounds.
Variables (R : realType) (m k : nat).
Local Notation X := (R_n R m).
Local Notation Y := (R_n R k).
Local Notation H := (Hom X Y).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation hY := (@euclidean_inner_productP R k).
Local Notation hH := (@euclidean_hom_inner_productP R m k).
Local Notation NX := (inner_norm hX).
Local Notation NY := (inner_norm hY).
Local Notation NH := (inner_norm hH).
Local Notation GX := (inner_norm_real_norm hX).
Local Notation GY := (inner_norm_real_norm hY).
Local Notation GH := (inner_norm_real_norm hH).
Local Notation hXY := (product_inner_productP hX hY).
Local Notation hP := (product_inner_productP hXY hH).
Local Notation P := ((X * Y) * H)%type.
Local Notation NP := (inner_norm hP).
Local Notation GP := (inner_norm_real_norm hP).
Local Notation NS := (fun t : R^o => `|t|).
Local Notation GS := (@scalar_absolute_value_norm R).
Local Notation NR := (fun z : R^o => `|z|).
Local Notation ZG :=
  (fun j => @ContinuousMultilinear.space R j P R^o NP NS GP GS).
Local Notation ZNG :=
  (fun j => @ContinuousMultilinear.norm R j P R^o NP NS GP GS).
Local Notation hZG :=
  (fun j => @ContinuousMultilinear.laws R j P R^o NP NS GP GS).
Local Notation jet V G j := (@regularity_integrand_jet R m k V G j).
Local Notation first := (@regularity_first R m k).
Local Notation second := (@regularity_second R m k).
Local Notation Q := (@euclidean_hom_inner_product R m k).
Local Notation e := (@coordinate_basis R m).

(** Source for [regularity_hom_dual_bound]: Federer 1.7.1, p. 28,
    ||Z|| <= C whenever |Z . sigma| <= C ||sigma|| for every sigma
    (take sigma = Z); used for P_nu and Q_nu in 5.2.15, p. 556. *)
Lemma regularity_hom_dual_bound (Z : H) (C : R) :
  0 <= C -> (forall s : H, `|Q Z s| <= C * NH s) -> NH Z <= C.
Proof.
move=> hC hb.
have h0 := inner_norm_nonnegative hH Z.
have hsq : NH Z * NH Z <= C * NH Z.
  by rewrite -expr2 inner_norm_sqr; exact: le_trans (ler_norm _) (hb Z).
have [->|hne] := eqVneq (NH Z) 0; first by [].
have hp : 0 < NH Z by rewrite lt_def hne h0.
by rewrite -(ler_pM2r hp).
Qed.

(** Source for [regularity_hom_inner_subl]: the inner product of
    1.7.9, p. 35, is linear in the first argument. *)
Lemma regularity_hom_inner_subl (A B s : H) : Q (A - B) s = Q A s - Q B s.
Proof.
rewrite (bilDl (inner_bilinear hH)) -[- B]scaleN1r.
by rewrite (bilZl (inner_bilinear hH)) scaleN1r.
Qed.

(** Source for [regularity_pair_sub]: subtraction in the product
    R^m x R^(n-m) x Hom(R^m, R^(n-m)) of 1.7.11, p. 36, is taken
    componentwise. *)
Lemma regularity_pair_sub (p q : P) :
  p - q = ((p.1.1 - q.1.1, p.1.2 - q.1.2), p.2 - q.2).
Proof. by case: p q=> [[? ?] ?] [[? ?] ?]. Qed.

(** Source for [regularity_coordinate_slot_norm]: |[0, sigma(e_i), 0]|
    <= ||sigma||, Federer 1.7.11, p. 36, and 1.7.9, p. 35. *)
Lemma regularity_coordinate_slot_norm (i : 'I_m) (s : H) :
  NP ((0, s (e i)), 0) <= NH s.
Proof.
apply: le_trans (regularity_product_norm_le _) _.
rewrite /= !inner_norm0 add0r addr0.
apply: le_trans (hilbert_hom_apply_bound s (e i)) _.
by rewrite regularity_coordinate_basis_norm mulr1.
Qed.

(** Source for [regularity_value_slot_norm]: |[0, y, 0]| <= |y|,
    Federer 1.7.11, p. 36. *)
Lemma regularity_value_slot_norm (y : Y) : NP ((0, y), 0) <= NY y.
Proof.
apply: le_trans (regularity_product_norm_le _) _.
by rewrite /= !inner_norm0 add0r addr0.
Qed.

(** Source for [regularity_direction_slot_norm]: |[e_i, y, 0]| <=
    1 + |y|, Federer 1.7.11, p. 36. *)
Lemma regularity_direction_slot_norm (i : 'I_m) (y : Y) :
  NP ((e i, y), 0) <= 1 + NY y.
Proof.
apply: le_trans (regularity_product_norm_le _) _.
by rewrite /= inner_norm0 addr0 regularity_coordinate_basis_norm.
Qed.

(** Source for [regularity_jet_norm_nonnegative]: the norm of
    D^p G(z) is nonnegative, Federer 1.10.5, p. 47. *)
Lemma regularity_jet_norm_nonnegative (p : nat) (z : ZG p) : 0 <= ZNG p z.
Proof.
exact: real_seminorm_nonnegative
  (continuous_multilinear_norm_is_norm GS (hZG p)).1 z.
Qed.

Variables (V : set P) (G : P -> R^o) (U : set X) (f : X -> Y) (i : 'I_m)
  (t : R) (W : set P) (E : set X) (a1 a2 a3 K K1 h delta : R).
Local Notation psi := (regularity_lift U f).
Local Notation ft := (difference_quotient f i t).
Local Notation seg := (regularity_segment U f i t).
Local Notation Acoef := (regularity_q2_coefficient V G U f i t).
Local Notation Pt := (regularity_q2_P V G U f i t).
Local Notation Qt := (regularity_q2_Q V G U f i t).
Hypotheses (hG : norm_class GP GS V G 3) (hWV : W `<=` V)
  (hWc : is_inner_convex W).
Hypotheses (ha1 : 0 <= a1) (ha2 : 0 <= a2) (ha3 : 0 <= a3) (hK : 0 <= K)
  (hK1 : 0 <= K1) (hh : 0 <= h).
Hypothesis hb1 : forall z, W z -> ZNG 1%N (jet V G 1%N z) <= a1.
Hypothesis hb2 : forall z, W z -> ZNG 2%N (jet V G 2%N z) <= a2.
Hypothesis hb3 : forall z, W z -> ZNG 3%N (jet V G 3%N z) <= a3.
Hypothesis hf : norm_class GX GY U f 1%N.
Hypothesis hUV : forall y, U y -> V (psi y).
Hypothesis hE : forall x, E x -> forall s, 0 <= s <= 1 ->
  U (x + (s * t) *: e i) /\ W (psi (x + (s * t) *: e i)).
Hypothesis hpsi : forall x y, E x -> E y -> forall s, 0 <= s <= 1 ->
  NP (psi (x + (s * t) *: e i) - psi (y + (s * t) *: e i)) <=
    K * real_power (NX (x - y)) delta.
Hypothesis hft : forall x, E x -> NY (ft x) <= K1.
Hypothesis hfth : forall x y, E x -> E y ->
  NY (ft x - ft y) <= h * real_power (NX (x - y)) delta.

(* G is of class 2 on V, Federer 3.1.11, p. 220. *)
Let hG2 : norm_class GP GS V G 2 := norm_class_lower (isT : (2 <= 3)%N) hG.

(* The endpoints 0 and 1 of the segment parameter. *)
Let h01 (s : R) : s = 0 \/ s = 1 -> 0 <= s <= 1.
Proof. by case=> ->; rewrite ?lexx ?ler01. Qed.

(* psi(x) lies in W, Federer 5.2.15, p. 555. *)
Let hpsi0 x : E x -> W (psi x).
Proof.
move=> hx; have := (hE hx (h01 (or_introl erefl))).2.
by rewrite mul0r scale0r addr0.
Qed.

(* psi(x + t e_i) lies in W, Federer 5.2.15, p. 555. *)
Let hpsi1 x : E x -> W (psi (x + t *: e i)).
Proof.
by move=> hx; have := (hE hx (h01 (or_intror erefl))).2; rewrite mul1r.
Qed.

(* phi_nu(s, x) = (1 - s) psi(x) + s psi(x + t e_i), p. 555. *)
Let hsegE x s : seg x s = (1 - s) *: psi x + s *: psi (x + t *: e i).
Proof.
by rewrite /regularity_segment scalerBl scale1r scalerBr addrA addrAC.
Qed.

(** Source for [regularity_segment_convex]: Federer 5.2.15, p. 555,
    phi_nu(s, x) lies in the convex set W. *)
Lemma regularity_segment_convex x : E x ->
  forall s, 0 <= s <= 1 -> W (seg x s).
Proof.
move=> hx s /andP [hs0 hs1]; rewrite hsegE.
exact: hWc (hpsi0 hx) (hpsi1 hx) s hs0 hs1.
Qed.

(* phi_nu(s, x) lies in V, Federer 5.2.15, p. 555. *)
Let hsegV x : E x -> forall s, 0 <= s <= 1 -> V (seg x s).
Proof. by move=> hx s hs; apply: hWV; exact: regularity_segment_convex. Qed.

(** Source for [regularity_segment_dist]: Federer 5.2.15, p. 556,
    |phi_nu(s, x) - phi_nu(s, y)| <= K |x - y|^delta. *)
Lemma regularity_segment_dist x y s : E x -> E y -> 0 <= s <= 1 ->
  NP (seg x s - seg y s) <= K * real_power (NX (x - y)) delta.
Proof.
move=> hx hy hs; have /andP [hs0 hs1] := hs.
have hx0 := hpsi hx hy (h01 (or_introl erefl)).
rewrite mul0r scale0r !addr0 in hx0.
have hx1 := hpsi hx hy (h01 (or_intror erefl)); rewrite mul1r in hx1.
rewrite !hsegE opprD addrACA -!scalerBr.
apply: le_trans (inner_norm_triangle hP _ _) _.
rewrite !inner_normZ !ger0_norm ?subr_ge0 //.
have hr := real_power_nonnegative (NX (x - y)) delta.
nra.
Qed.

(** Source for [regularity_q2_coefficient_holder]: Federer 5.2.15,
    p. 556, ||A_nu(x) - A_nu(y)|| <= alpha_3 K |x - y|^delta. *)
Lemma regularity_q2_coefficient_holder x y : E x -> E y ->
  (symmetric_operator_norm GH.1 NR (Acoef x - Acoef y)%R <=
    (a3 * K * real_power (NX (x - y)) delta)%:E)%E.
Proof.
move=> hx hy; set rp := real_power (NX (x - y)) delta.
have hrp : 0 <= rp := real_power_nonnegative _ _.
have hc0 : 0 <= a3 * K * rp by rewrite !mulr_ge0.
apply: regularity_form_distance hc0 _ => s u.
rewrite (regularity_q2_coefficientE hG2 s u (hsegV hy)).
rewrite (regularity_q2_coefficientE hG2 s u (hsegV hx)).
apply: segment_average_dist.
- exact: regularity_second_segment_regular hG2 (hsegV hy).
- exact: regularity_second_segment_regular hG2 (hsegV hx).
move=> r hr.
apply: le_trans (regularity_second_difference_bound _ _ hG (leqnn 3) hWV hWc
  ha3 hb3 (regularity_segment_convex hy hr)
  (regularity_segment_convex hx hr)) _.
rewrite !regularity_product_norm_hom.
have hd := regularity_segment_dist hy hx hr.
have hsym : NX (y - x) = NX (x - y) by rewrite -[LHS]inner_normN opprB.
rewrite hsym -/rp in hd.
have hn : 0 <= a3 * NH s * NH u by rewrite !mulr_ge0 ?inner_norm_nonnegative.
apply: le_trans (ler_wpM2l hn hd) _.
by rewrite le_eqVlt; apply/orP; left; apply/eqP; ring.
Qed.

(** Source for [regularity_q2_coefficient_close]: Federer 5.2.15,
    p. 555, A_nu(x0) lies within e of A(x0) when D^2 G stays within e
    of D^2 G(psi(x0)) on W. *)
Lemma regularity_q2_coefficient_close (x0 : X) (A0 : S_m H R^o 2)
    (e0 : R) :
  E x0 -> 0 <= e0 ->
  (forall s u : H,
    A0 [tuple s; u] = second V G ((0, 0), s) ((0, 0), u) (psi x0)) ->
  (forall z w1 w2, W z ->
    `|second V G w1 w2 z - second V G w1 w2 (psi x0)| <=
      e0 * NP w1 * NP w2) ->
  (symmetric_operator_norm GH.1 NR (A0 - Acoef x0)%R <= e0%:E)%E.
Proof.
move=> hx he hA hclose; apply: regularity_form_distance he _ => s u.
rewrite (regularity_q2_coefficientE hG2 s u (hsegV hx)) hA.
rewrite -(segment_average_const
  (second V G ((0, 0), s) ((0, 0), u) (psi x0))).
apply: segment_average_dist.
- exact: regularity_second_segment_regular hG2 (hsegV hx).
- exact: segment_regular_const.
move=> r hr.
apply: le_trans (hclose _ _ _ (regularity_segment_convex hx hr)) _.
by rewrite !regularity_product_norm_hom.
Qed.

(* The integrand of P_nu is continuous in s, p. 555. *)
Let hPreg x w : E x ->
  segment_regular (fun r => first V G w (psi (x + (r * t) *: e i))).
Proof.
move=> hx.
have hc := norm_class_zero_composition (regularity_lift_class_zero hf)
  (regularity_first_class_zero w hG2).
have hl := @norm_class_zero_along_affine_line R X R^o NX NS GX _ _ x
  (t *: e i) hc.
have -> : (fun r => first V G w (psi (x + (r * t) *: e i))) =
    (fun r => first V G w (psi (x + r *: (t *: e i)))).
  by apply: funext=> r; rewrite scalerA.
exists (fun r => U (x + r *: (t *: e i)) /\ V (psi (x + r *: (t *: e i)))).
split=> // r hr; rewrite scalerA; split; first exact: (hE hx hr).1.
exact: hUV (hE hx hr).1.
Qed.

(* The defining identity of P_nu, Federer 5.2.15, p. 555. *)
Let hPE x s : E x -> Q (Pt x) s = segment_average (fun r =>
    first V G ((0, s (e i)), 0) (psi (x + (r * t) *: e i))).
Proof.
move=> hx; have hPE := regularity_q2_PE (x := x) hG2 s hf hUV.
by apply: hPE=> r hr; exact: (hE hx hr).1.
Qed.

(** Source for [regularity_q2_P_bound]: Federer 5.2.15, p. 556,
    ||P_nu(x)|| <= alpha_1. *)
Lemma regularity_q2_P_bound x : E x -> NH (Pt x) <= a1.
Proof.
move=> hx; apply: regularity_hom_dual_bound ha1 _ => s.
rewrite hPE //; apply: segment_average_bound; first exact: hPreg.
move=> r hr; apply: le_trans (regularity_first_bound V G _ _) _.
apply: le_trans (ler_wpM2r (inner_norm_nonnegative hP _)
  (hb1 (hE hx hr).2)) _.
exact: ler_pM ha1 (inner_norm_nonnegative hP _) (lexx _)
  (regularity_coordinate_slot_norm i s).
Qed.

(** Source for [regularity_q2_P_holder]: Federer 5.2.15, p. 556,
    ||P_nu(x) - P_nu(y)|| <= alpha_2 K |x - y|^delta. *)
Lemma regularity_q2_P_holder x y : E x -> E y ->
  NH (Pt x - Pt y) <= a2 * K * real_power (NX (x - y)) delta.
Proof.
move=> hx hy; set rp := real_power (NX (x - y)) delta.
have hrp : 0 <= rp := real_power_nonnegative _ _.
apply: regularity_hom_dual_bound; first by rewrite !mulr_ge0.
move=> s; rewrite regularity_hom_inner_subl !hPE //.
apply: segment_average_dist; [exact: hPreg|exact: hPreg|].
move=> r hr.
apply: le_trans (regularity_first_difference_bound _ hG (isT : (2 <= 3)%N)
  hWV hWc ha2 hb2 (hE hx hr).2 (hE hy hr).2) _.
apply: le_trans (regularity_q2_mul3 ha2 (lexx _)
  (inner_norm_nonnegative hP _) (regularity_coordinate_slot_norm i s)
  (inner_norm_nonnegative hP _) (hpsi hx hy hr)) _.
by rewrite le_eqVlt; apply/orP; left; apply/eqP; rewrite -/rp; ring.
Qed.

(* The defining identity of Q_nu, Federer 5.2.15, p. 555. *)
Let hQE x s : E x -> Q (Qt x) s = segment_average (fun r =>
    second V G ((0, 0), s) ((e i, ft x), 0) (seg x r)).
Proof.
move=> hx; have hQE := regularity_q2_QE (x := x) hG2 s.
by apply: hQE=> r hr; exact: hsegV.
Qed.

(** Source for [regularity_q2_Q_bound]: Federer 5.2.15, p. 556,
    ||Q_nu(x)|| <= alpha_2 (1 + K1). *)
Lemma regularity_q2_Q_bound x : E x -> NH (Qt x) <= a2 * (1 + K1).
Proof.
move=> hx; have := hK1 => hK1'.
apply: regularity_hom_dual_bound; first by rewrite mulr_ge0 //; lra.
move=> s; rewrite hQE //; apply: segment_average_bound.
  exact: regularity_second_segment_regular hG2 (hsegV hx).
move=> r hr; apply: le_trans (regularity_second_bound V G _ _ _) _.
rewrite regularity_product_norm_hom.
apply: le_trans (regularity_q2_mul3 (regularity_jet_norm_nonnegative _)
  (hb2 (regularity_segment_convex hx hr)) (inner_norm_nonnegative hH s)
  (lexx _) (inner_norm_nonnegative hP _)
  (le_trans (regularity_direction_slot_norm i (ft x))
    (lerD (lexx 1) (hft hx)))) _.
by rewrite le_eqVlt; apply/orP; left; apply/eqP; ring.
Qed.

(* D^2 G(z) is linear in the second slot, 3.1.11, p. 219. *)
Let hsecB w1 u v z :
  second V G w1 (u - v) z = second V G w1 u z - second V G w1 v z.
Proof.
have hl := (regularity_second_bilinear V G z).2 w1 (-1) v u.
rewrite /= in hl.
by rewrite addrC -scaleN1r hl ?mulN1r ?scaleN1r addrC.
Qed.

(** Source for [regularity_q2_Q_holder]: Federer 5.2.15, p. 556,
    ||Q_nu(x) - Q_nu(y)|| <= (alpha_3 (1 + K1) K + alpha_2 h)
    |x - y|^delta. *)
Lemma regularity_q2_Q_holder x y : E x -> E y ->
  NH (Qt x - Qt y) <=
    (a3 * (1 + K1) * K + a2 * h) * real_power (NX (x - y)) delta.
Proof.
move=> hx hy; set rp := real_power (NX (x - y)) delta.
have hrp : 0 <= rp := real_power_nonnegative _ _.
apply: regularity_hom_dual_bound.
  by have := hK1 => hK1'; rewrite mulr_ge0 // addr_ge0 // !mulr_ge0 //; lra.
move=> s; rewrite regularity_hom_inner_subl !hQE //.
apply: segment_average_dist.
- exact: regularity_second_segment_regular hG2 (hsegV hx).
- exact: regularity_second_segment_regular hG2 (hsegV hy).
move=> r hr.
set ss := ((0, 0), s) : P.
set wx := ((e i, ft x), 0) : P.
set wy := ((e i, ft y), 0) : P.
have hw : wx - wy = ((0, ft x - ft y), 0).
  by rewrite regularity_pair_sub /= !subrr.
have hsplit : second V G ss wx (seg x r) - second V G ss wy (seg y r) =
    (second V G ss wx (seg x r) - second V G ss wx (seg y r)) +
    second V G ss (wx - wy) (seg y r).
  by rewrite hsecB addrA subrK.
rewrite hsplit; apply: le_trans (ler_normD _ _) _.
have hA : `|second V G ss wx (seg x r) - second V G ss wx (seg y r)| <=
    a3 * NH s * (1 + K1) * (K * rp).
  apply: le_trans (regularity_second_difference_bound _ _ hG (leqnn 3) hWV
    hWc ha3 hb3 (regularity_segment_convex hx hr)
    (regularity_segment_convex hy hr)) _.
  rewrite /ss regularity_product_norm_hom.
  apply: regularity_q2_mul3.
  - by rewrite mulr_ge0 ?inner_norm_nonnegative.
  - exact: lexx.
  - exact: inner_norm_nonnegative.
  - exact: le_trans (regularity_direction_slot_norm i (ft x))
      (lerD (lexx 1) (hft hx)).
  - exact: inner_norm_nonnegative.
  - exact: regularity_segment_dist.
have hB : `|second V G ss (wx - wy) (seg y r)| <= a2 * NH s * (h * rp).
  apply: le_trans (regularity_second_bound V G _ _ _) _.
  rewrite /ss regularity_product_norm_hom hw.
  apply: regularity_q2_mul3.
  - exact: regularity_jet_norm_nonnegative.
  - exact: hb2 (regularity_segment_convex hy hr).
  - exact: inner_norm_nonnegative.
  - exact: lexx.
  - exact: inner_norm_nonnegative.
  - exact: le_trans (regularity_value_slot_norm _) (hfth hx hy).
apply: le_trans (lerD hA hB) _.
by rewrite le_eqVlt; apply/orP; left; apply/eqP; ring.
Qed.
End RegularityQ2DataBounds.
