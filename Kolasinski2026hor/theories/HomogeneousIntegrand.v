(** MK2, Lemma 6.31, p. 29. Lift the integrand to a function on
    the base point, range and derivative variables as in Theorem 6.29. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets reals constructive_ereal ereal topology ring.
From Federer Require Import Hom GrassmannAbbreviations EuclideanInnerProduct
  EuclideanHomInnerCharts InnerNorm InnerNormInequalities InnerMetric HilbertFormCompactness
  RealNormUP NormMetric NormDifferentialUP NormDifferentialLinear
  NormDifferentialChain NormDifferentialDirectional NormDifferentialLocal NormDifferentialFiniteCalculus
  NormOpenDomainLaws NormRegularity NormRegularityLinearMaps NormRegularityOperations
  NormCompactFunctionBound NormHigherDifferential NormHigherDifferentialUnique
  ProductInner ProductInnerNormBounds RegularityStatement RegularityOmegaHolder
  RegularityLiftCalculus CurrentMapDifferential
  EuclideanLebesgueDimensions MeasureSubsetIntegral SummableRealFunctionUP
  RealSubsetIntegralAgreement EllipticSystemForms
  ContinuousMultilinearUP ContinuousMultilinearSealed ContinuousMultilinearNorm
  ContinuousMultilinearEvaluationBound ConcatenatedFamilies
  MultilinearArguments MultilinearSuccessorArguments
  NormHigherDifferentialUP NormHigherDifferentialFields NormHigherDifferentialLocal
  InnerBoundedness InnerNormTopologyAdapters HomInner HomSpaceTopology FiniteCoordinates
  RegularityJetBounds RegularityJetPartials RegularityHolderTwoLocal
  HoStatement HoQualitative HoScaledNormLaws HolderConstantCalculus
  Distributions SmoothCompactSet SmoothTestRepresentation
  HolderConstant RealPower MetricClosedBalls CoveringFamilyUP SymmetricForms.
From MK2 Require Import EllipticOperators LegendreSet HomogeneousEstimate.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section HomogeneousIntegrand.
Variables (R : realType) (m k : nat).
Local Notation X := (R_n R m).
Local Notation Y := (R_n R k).
Local Notation H := (Hom X Y).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation hY := (@euclidean_inner_productP R k).
Local Notation hH := (@euclidean_hom_inner_productP R m k).
Local Notation hXY := (product_inner_productP hX hY).
Local Notation hP := (product_inner_productP hXY hH).
Local Notation P := [the lmodType R of ((X * Y) * H)%type].
Local Notation NH := (inner_norm hH).
Local Notation NP := (inner_norm hP).
Local Notation GX := (inner_norm_real_norm hX).
Local Notation GY := (inner_norm_real_norm hY).
Local Notation GH := (inner_norm_real_norm hH).
Local Notation GP := (inner_norm_real_norm hP).
Local Notation GS := (@scalar_absolute_value_norm R).
Local Notation NS := (fun z : R^o => `|z|).
Local Notation D := (@current_map_differential R m k).
Local Notation T := (inner_metric_space hX).
Local Notation TH := (inner_metric_space hH).
Local Notation B := (@metric_closed_ball R T).
Local Notation Bo := (@metric_open_ball R T).
Local Notation projH :=
  (@product_second_projection_hom R [the lmodType R of (X * Y)%type] H).
Local Notation ZH := (fun j => @ContinuousMultilinear.space R j H R^o NH NS GH GS).
Local Notation ZP := (fun j => @ContinuousMultilinear.space R j P R^o NP NS GP GS).
Local Notation evH := (fun j => @ContinuousMultilinear.evaluation R j H R^o NH NS GH GS).
Local Notation evP := (fun j => @ContinuousMultilinear.evaluation R j P R^o NP NS GP GS).
Local Notation ZNH := (fun j => @ContinuousMultilinear.norm R j H R^o NH NS GH GS).
Local Notation ZNP := (fun j => @ContinuousMultilinear.norm R j P R^o NP NS GP GS).
Local Notation hZH := (fun j => @ContinuousMultilinear.laws R j H R^o NH NS GH GS).
Local Notation hZP := (fun j => @ContinuousMultilinear.laws R j P R^o NP NS GP GS).

(** Source for [mk2_6_31_lifted_integrand]: the definition of the
    lifted integrand in the proof of Lemma 6.31, p. 29. *)
Definition mk2_6_31_lifted_integrand (G : H -> R^o) (p : P) := G p.2.

Local Lemma lift_projection_bounded : norm_bounded_linear NP NH projH.
Proof.
exists 1; split; first exact: ler01.
by move=> p; change (is_true (NH p.2 <= 1 * NP p));
  rewrite mul1r; exact: product_inner_second_norm_bound.
Qed.

(** Source for [mk2_6_31_lifted_class]: the lifted integrand in
    Lemma 6.31 has each differentiability class of the original. *)
Lemma mk2_6_31_lifted_class (G : H -> R^o) j :
  norm_class GH GS setT G j ->
  norm_class GP GS setT (mk2_6_31_lifted_integrand G) j.
Proof.
move=> hG.
exact: (@norm_class_precompose_linear R P H R^o NP NH NS GP GH GS
  setT G projH j lift_projection_bounded hG).
Qed.

Local Lemma lift_differential (G : H -> R^o) (z : P) (L : Hom H R^o) :
  has_norm_differential NH NS setT G z.2 L ->
  has_norm_differential NP NS setT (mk2_6_31_lifted_integrand G) z
    (hom_comp L projH).
Proof.
move=> hL.
have hProjection := @norm_differential_linear R P H NP NH GP GH
  setT z projH (norm_full_domain_interior NP z) lift_projection_bounded.
have hChain := norm_differential_chain GP GH GS hProjection hL.
exact: (norm_differential_restrict (fun _ (_ : True) => conj I I)
  (norm_full_domain_interior NP z) hChain).
Qed.

(** Source for [mk2_6_31_lifted_first]: in the proof of Lemma 6.31,
    the first differential ignores the first two variables. *)
Lemma mk2_6_31_lifted_first (G : H -> R^o) (z w : P) (L : Hom H R^o) :
  norm_class GH GS setT G 1%N ->
  has_norm_differential NH NS setT G z.2 L ->
  regularity_first setT (mk2_6_31_lifted_integrand G) w z = L w.2.
Proof.
move=> hG hL.
have [L' [hL' hValue]] :=
  @regularity_first_field R m k setT (mk2_6_31_lifted_integrand G) z
    (mk2_6_31_lifted_class hG) Logic.I.
rewrite -(hValue w) (norm_differential_unique GP GS hL' (lift_differential hL)).
by rewrite hom_compE.
Qed.

(** Source for [mk2_6_31_lifted_second]: the Hessian used in Theorem
    6.29 for the lifted integrand is the Hessian of G on its
    derivative-variable arguments. *)
Lemma mk2_6_31_lifted_second (G : H -> R^o) (dG : H -> Hom H R^o)
    (z w v : P) (L : Hom H R^o) :
  norm_class GH GS setT G 2%N ->
  (forall s, has_norm_differential NH NS setT G s (dG s)) ->
  has_norm_differential NH NS setT (fun s => dG s w.2) z.2 L ->
  regularity_second setT (mk2_6_31_lifted_integrand G) w v z = L v.2.
Proof.
move=> hG hDG hL.
have [L' [hL' hValue]] :=
  @regularity_first_differential R m k setT (mk2_6_31_lifted_integrand G) w z
    (mk2_6_31_lifted_class hG) Logic.I.
have hG1 := norm_class_lower (isT : (1 <= 2)%N) hG.
have hFun : (fun y : P => (regularity_first setT (mk2_6_31_lifted_integrand G) w y : R^o)) =
    mk2_6_31_lifted_integrand (fun s => dG s w.2).
  apply: funext=> y.
  exact: (@mk2_6_31_lifted_first G y w (dG y.2) hG1 (hDG y.2)).
rewrite hFun in hL'.
rewrite -(hValue v) (norm_differential_unique GP GS hL' (lift_differential hL)).
by rewrite hom_compE.
Qed.

(** Source for [mk2_6_31_lifted_equation]: the Euler–Lagrange
    equation in the proof of Lemma 6.31 becomes hypothesis (iii)
    of Theorem 6.29 after lifting the integrand. *)
Lemma mk2_6_31_lifted_equation (U : set X) (f : X -> Y)
    (G : H -> R^o) (dG : H -> Hom H R^o) :
  norm_class GH GS setT G 1%N ->
  (forall s, has_norm_differential NH NS setT G s (dG s)) ->
  (forall theta, is_elliptic_system_test U theta ->
    is_measure_subset_integral (@euclidean_lebesgue_measure R m) U
      (real_total_integrand (fun x => dG (D U f x) (D U theta x))) 0%:E) ->
  forall theta, is_elliptic_system_test U theta ->
    is_measure_subset_integral (@euclidean_lebesgue_measure R m) U
      (real_total_integrand (fun x =>
        regularity_first setT (mk2_6_31_lifted_integrand G)
          ((0, theta x), D U theta x) (regularity_lift U f x))) 0%:E.
Proof.
move=> hG hDG hEq theta hTest.
apply: (real_subset_integral_agreement _ (hEq theta hTest))=> x _.
symmetry.
exact: (@mk2_6_31_lifted_first G (regularity_lift U f x)
  ((0, theta x), D U theta x) (dG (D U f x)) hG (hDG _)).
Qed.
(** Source for [mk2_6_31_lifted_jet_value]: the differentiated
    integrand in Lemma 6.31, p. 29. At every order, evaluate on
    the derivative-variable components of the arguments. *)
Lemma mk2_6_31_lifted_jet_value (G : H -> R^o) :
  (forall j, norm_class GH GS setT G j) ->
  forall j (z : P) (p : ZP j) (s : ZH j) (args : {ffun 'I_j -> P}),
    has_norm_higher_differential NP evP ZNP setT (mk2_6_31_lifted_integrand G) j z p ->
    has_norm_higher_differential NH evH ZNH setT G j z.2 s ->
    evP j args p = evH j [ffun l => (args l).2] s.
Proof.
move=> hG; elim=> [|j ih] z p s args hPj hHj.
  have eP : args = [ffun l : 'I_0 => (0 : P)].
    by apply/ffunP=> l; have := ltn_ord l; rewrite ltn0.
  have eH : [ffun l : 'I_0 => (args l).2] = [ffun l : 'I_0 => (0 : H)].
    by apply/ffunP=> l; have := ltn_ord l; rewrite ltn0.
  by rewrite eH eP hPj.2 hHj.2.
have [_ [Dp [hDp _]]] := mk2_6_31_lifted_class (hG j).
have [_ [Dh [hDh _]]] := hG j.
have [Lp [hLp hEvalP]] := @norm_higher_differential_field_step_elim
  R P R^o NP GP ZP evP ZNP setT (mk2_6_31_lifted_integrand G) j Dp z p hDp hPj.
have [Lh [hLh hEvalH]] := @norm_higher_differential_field_step_elim
  R H R^o NH GH ZH evH ZNH setT G j Dh z.2 s hDh hHj.
have [u [v ->]] := multilinear_successor_arguments_surjective args.
pose uH := [ffun l : 'I_j => (u l).2].
have eArgs :
    [ffun l => (multilinear_successor_arguments u v l).2] =
    multilinear_successor_arguments uH v.2.
  apply/ffunP=> l; rewrite ffunE /multilinear_successor_arguments
    /multilinear_arguments_cast /multilinear_arguments_join !ffunE.
  by case: (split_ordP (cast_ord (esym (addn1 j)) l))=> a ->;
    rewrite ?concatenate_family_l ?concatenate_family_r /uH !ffunE.
rewrite eArgs -hEvalP -hEvalH.
have hP := norm_differential_postcompose GP hLp
  (continuous_multilinear_evaluation_bounded GP (hZP j) u).
have hH := norm_differential_postcompose GH hLh
  (continuous_multilinear_evaluation_bounded GH (hZH j) uH).
have eFun : (fun y : P => evP j u (Dp y)) =
    mk2_6_31_lifted_integrand (fun y => evH j uH (Dh y)).
  by apply: funext=> y; exact: ih (hDp y Logic.I) (hDh y.2 Logic.I).
rewrite eFun in hP.
have eLin := norm_differential_unique GP GS hP (lift_differential hH).
by move: (congr1 (fun L : Hom P R^o => L v) eLin); rewrite !hom_compE.
Qed.

(** Source for [mk2_6_31_lifted_jet_bound]: equation
    [eq:schauder:data] in the proof of Lemma 6.31, p. 29.
    The projection has norm at most one, so a bound for the
    original derivative is a bound for the lifted derivative. *)
Lemma mk2_6_31_lifted_jet_bound (G : H -> R^o) j (z : P)
    (p : ZP j) (s : ZH j) :
  (forall i, norm_class GH GS setT G i) ->
  has_norm_higher_differential NP evP ZNP setT (mk2_6_31_lifted_integrand G) j z p ->
  has_norm_higher_differential NH evH ZNH setT G j z.2 s ->
  ZNP j p <= ZNH j s.
Proof.
move=> hG hp hs.
have hNormP := continuous_multilinear_norm_laws (hZP j) p.
have hNormH := continuous_multilinear_norm_laws (hZH j) s.
have hN0 := multilinear_operator_nonnegative hNormH.
apply: (multilinear_operator_least hNormP hN0)=> u.
rewrite (mk2_6_31_lifted_jet_value hG u hp hs).
apply: le_trans (multilinear_operator_bound hNormH _) _.
apply: ler_wpM2l; first exact: hN0.
apply: ler_prod=> i _; rewrite ffunE; apply/andP; split.
  exact: inner_norm_nonnegative.
exact: product_inner_second_norm_bound.
Qed.

(** Source for [mk2_6_31_integrand_bounds]: the numbers Lambda_G^(p)
    are finite in the proof of Lemma 6.31, p. 29. Choose finite upper
    bounds for the actual derivatives of the original integrand on the
    closed unit ball. *)
Lemma mk2_6_31_integrand_bounds (G : H -> R^o) :
  (forall j, norm_class GH GS setT G j) ->
  exists alpha : nat -> R,
  (forall j, 0 <= alpha j) /\
  forall j (w : P), NH w.2 <= 1 ->
    ZNP j (regularity_integrand_jet setT (mk2_6_31_lifted_integrand G) j w) <= alpha j.
Proof.
move=> hG.
pose K := [set s : H | NH s <= 1].
have hC : @compact (inner_metric_space hH) K.
  apply: inner_unit_ball_compact.
  pose hH' := @hom_inner_productP R X Y _ _ hX hY m
    (@coordinate_basis R m) (@coordinate_basisP R m).
  have eH : hH = hH' by apply: Prop_irrelevance.
  rewrite eH.
  exact: (@hom_space_boundedly_compact R X Y _ _ hX hY m
    (@coordinate_basis R m) (@coordinate_basisP R m) k
    (@coordinate_basis R k) (@coordinate_basisP R k)).
pose inc (x : inner_metric_space hH) := x : real_norm_metric_space GH.
have hInc : continuous inc.
  by apply/continuousP=> V hV; exact: (inner_norm_openP hH V).2 hV.
have eK : inc @` K = K.
  by apply/seteqP; split=> [s [t ht <-] | s hs]; [exact: ht | exists s].
have hKC : @compact (real_norm_metric_space GH) K.
  by move: (continuous_compact (continuous_subspaceT hInc) hC); rewrite eK.
have hOne j : exists a : R, 0 <= a /\ forall w : P, K w.2 ->
    ZNP j (regularity_integrand_jet setT (mk2_6_31_lifted_integrand G) j w) <= a.
  have [_ [Dh [hDh hCont]]] := hG j.
  have hNormH := continuous_multilinear_norm_is_norm GS (hZH j).
  have [a [ha hBound]] := @norm_class_zero_compact_bounded R H (ZH j) NH (ZNH j)
    GH hNormH setT K Dh hKC (fun _ _ => Logic.I) hCont.
  exists a; split; first exact: ltW.
  move=> w hw; apply: le_trans _ (hBound w.2 hw).
  have [hJet _] := @regularity_jet_bound_fields R P R^o NP NS GP GS setT
    (mk2_6_31_lifted_integrand G) j (mk2_6_31_lifted_class (hG j)).
  exact: (mk2_6_31_lifted_jet_bound hG (hJet j (leqnn j) w Logic.I)
    (hDh w.2 Logic.I)).
have [alpha hAlpha] := choice hOne.
exists alpha; split=> j; [exact: (hAlpha j).1|exact: (hAlpha j).2].
Qed.

(** Source for [mk2_6_31_schauder_estimate]: Lemma 6.31, p. 29.
    Apply Theorem 6.29 to the actual derivative-only integrand
    on the closed half-radius ball as in the manuscript. The sum
    uses the original radius in its weights and the closed
    quarter-radius ball for evaluation. *)
Theorem mk2_6_31_schauder_estimate (G : H -> R^o) (dG : H -> Hom H R^o)
    (Hess : H -> S_m H R^o 2) (lam : R) :
  (0 < m)%N -> 0 < lam -> lam < 1 ->
  (forall j, norm_class GH GS setT G j) ->
  (forall s, has_norm_differential NH NS setT G s (dG s)) ->
  (forall s u, exists L : Hom H R^o,
    has_norm_differential NH NS setT (fun t => dG t u) s L /\
    forall v, L v = Hess s [tuple u; v]) ->
  (forall s t, lam * NH t ^+ 2 <= elliptic_form_value (Hess s) t t <=
    lam^-1 * NH t ^+ 2) ->
  exists eta0 : R, 0 < eta0 /\ eta0 < 1 /\
  forall q, (2 <= q)%N ->
  exists Gamma : R,
  forall (f : X -> Y) (b : T) (r eta : R), 0 < r -> eta <= eta0 ->
  let U := Bo b r in
    (forall j, norm_class GX GY U f j) ->
    (forall theta, is_elliptic_system_test U theta ->
      is_measure_subset_integral (@euclidean_lebesgue_measure R m) U
        (real_total_integrand (fun x => dG (D U f x) (D U theta x))) 0%:E) ->
    (@ho_scaled_norm R T TH NH (D U f) U r (1 / 2) <= eta%:E)%E ->
    (mk2_6_31_quarter_sum f b (r / 2) q <= (Gamma * eta)%:E)%E.
Proof.
move=> hm hlam hlam1 hG hdG hHess hBounds.
have hc : 0 < lam / 2 by rewrite divr_gt0 ?ltr0n.
have hM : lam / 2 < 2 * lam^-1.
  apply: lt_trans (_ : (1 : R) < _); last first.
    by rewrite ltr_pdivlMr // mul1r; apply: lt_trans hlam1 _; rewrite ltr1n.
  by rewrite ltr_pdivrMr ?ltr0n // mul1r; apply: lt_trans hlam1 _; rewrite ltr1n.
have [alpha [hAlpha hLiftBound]] := mk2_6_31_integrand_bounds hG.
have [eta0 [h0 [h1 hOrder]]] :=
  @mk2_6_31_quarter_estimate_prepared R m k (lam / 2) (2 * lam^-1)
    (alpha 3%N) hm hc hM (hAlpha 3%N).
exists eta0; split=> //; split=> // q hq.
have [Gamma hApply] := hOrder q hq.
exists (Gamma (ho_lambda_zero alpha q)).
move=> f b r eta hr heta /= hf hEL hInitial.
pose U := Bo b r.
pose V := (@setT P).
pose Z := [set w : P | NH w.2 <= 1].
pose F := mk2_6_31_lifted_integrand G.
pose A (x : X) := Hess (D U f x).
have hrho : 0 < r / 2 by rewrite divr_gt0 ?ltr0n.
have hlt : r / 2 < r by rewrite ltr_pdivrMr ?ltr0n // mulr_natr mulr2n ltrDl.
have hBU : B b (r / 2) `<=` U.
  by move=> x hx; exact: le_lt_trans hx hlt.
have hb : U b by rewrite /U /metric_open_ball /= mdistxx.
have hDH : (holder_constant U (D U f : T -> TH) (1 / 2) < +oo)%E.
  have hWeighted := le_trans
    (@ho_scaled_norm_ge_holder R T TH NH (D U f) U r (1 / 2) b
      (inner_norm_nonnegative hH) hb)
    hInitial.
  have hp : (0 < (real_power r (1 / 2))%:E)%E.
    by rewrite lte_fin; exact: real_power_strictly_positive.
  have hFin : (real_power r (1 / 2))%:E \is a fin_num by rewrite fin_numE.
  rewrite -(@lte_pmul2l R _ hFin hp) (gt0_muley hp).
  exact: le_lt_trans hWeighted (ltry eta).
have hEquation := mk2_6_31_lifted_equation (hG 1%N) hdG hEL.
have hSecond (w : P) (u v : H) :
    regularity_second V F ((0, 0), u) ((0, 0), v) w = Hess w.2 [tuple u; v].
  have [L [hL hValue]] := hHess w.2 u.
  by rewrite (@mk2_6_31_lifted_second G dG w ((0, 0), u) ((0, 0), v)
    L (hG 2%N) hdG hL) hValue.
have hZConv (w t : P) : Z w -> Z t ->
    forall s : R, 0 <= s <= 1 -> Z ((1 - s) *: w + s *: t).
  move=> hw ht s /andP[hs hs1].
  change (is_true (NH ((1 - s) *: w.2 + s *: t.2) <= 1)).
  apply: le_trans (inner_norm_triangle hH _ _) _.
  have h0s : 0 <= 1 - s by rewrite subr_ge0.
  rewrite !inner_normZ (ger0_norm h0s) (ger0_norm hs).
  have h := lerD (ler_wpM2l h0s hw) (ler_wpM2l hs ht).
  by move: h; rewrite !mulr1 subrK.
have hZf x : B b (r / 2) x -> Z (regularity_lift U f x).
  move=> hx.
  have hValue := @ho_scaled_norm_ge_value R T TH NH (D U f) U r (1 / 2) x (hBU x hx).
  have hNear : NH (D U f x) <= eta.
    by move: (le_trans hValue hInitial); rewrite lee_fin.
  exact: le_trans hNear (le_trans heta (ltW h1)).
have hW w : Z w -> exists Ups,
    ho_legendre_set (lam / 2) (2 * lam^-1) Ups /\
    forall u v : H, Ups [tuple u; v] = regularity_second V F ((0, 0), u) ((0, 0), v) w.
  move=> hw; exists (Hess w.2); split; last by move=> u v; rewrite hSecond.
  apply/mk2_6_19_ho_legendre_set.
  exact: mk2_6_31_hessian_bounds hlam (hBounds w.2).
have hHyp : ho_hypotheses (lam / 2) (2 * lam^-1) q V F U f
    (1 / 2) A b (r / 2) Z alpha.
  split; first exact: hq.
  split; first exact: openT.
  split; first exact: mk2_6_31_lifted_class.
  split; first exact: ho_open_ball_norm_open.
  split; first exact: hf.
  split; first exact: hDH.
  split; first by move=> x hx.
  split; first exact: hEquation.
  split.
    by move=> x hx u v; rewrite hSecond.
  split; first exact: hrho.
  split; first exact: hBU.
  split; first by move=> w hw.
  split; first exact: hZConv.
  split; first exact: hZf.
  split; last exact: hW.
  by move=> p w _ hw; exact: hLiftBound.
have hIndependent (z w : P) : V z -> V w -> z.2 = w.2 -> F z = F w.
  by move=> _ _ e; rewrite /F /mk2_6_31_lifted_integrand e.
exact: (hApply V F f A b r Z alpha eta hr heta erefl hHyp hIndependent hInitial).
Qed.

(** Source for [mk2_6_31_zero_distribution_equation]: the
    test integral at the start of the proof of Lemma 6.31, p. 29,
    is the action of the zero Euler–Lagrange distribution. *)
Lemma mk2_6_31_zero_distribution_equation (U : set X)
    (hU : forall x, U x -> norm_domain_interior (inner_norm hX) U x)
    (f : X -> Y) (dG : H -> Hom H R^o) :
  @mk2_6_2_L_action R m k U hU U dG (D U f) 0 ->
  forall theta, is_elliptic_system_test U theta ->
    is_measure_subset_integral (@euclidean_lebesgue_measure R m) U
      (real_total_integrand (fun x => dG (D U f x) (D U theta x))) 0%:E.
Proof.
move=> hAction theta [hTheta [K [hCompact [hKU hOff]]]].
pose TX := real_norm_metric_space GX.
pose inc (x : T) := x : TX.
have hInc : continuous inc.
  by apply/continuousP=> V hV; exact: (inner_norm_openP hX V).2 hV.
have eK : inc @` K = K.
  by apply/seteqP; split=> [s [t ht <-] | s hs]; [exact: ht | exists s].
have hK : @compact TX K.
  by move: (continuous_compact (continuous_subspaceT hInc) hCompact); rewrite eK.
pose KC := @Build_smooth_compact_set R X (inner_norm hX) GX U K hKU hK.
pose E := @distribution_smooth_space R X Y _ _ GX GY U hU.
pose ev := @distribution_smooth_value R X Y _ _ GX GY U hU.
pose hE := @distribution_smooth_laws R X Y _ _ GX GY U hU.
have [phi hPhi] := @smooth_test_represents_compact_function R X Y _ _ GX GY
  U E ev hE KC theta hTheta hOff.
have hInt := hAction phi.
rewrite setIid linear0 hom_zeroE oppr0 in hInt.
apply: (real_subset_integral_agreement _ hInt)=> x hx.
by rewrite (regularity_differential_agree_value (hTheta 1%N)
  (fun y hy=> Logic.eq_sym (hPhi y hy)) hx).
Qed.

(** Source for [mk2_6_31_original_ball_sum]: the displayed
    conclusion of Lemma 6.31, p. 29. The jet is taken on the
    original domain, with the original radius in the weights. *)
Definition mk2_6_31_original_ball_sum (f : X -> Y) (b : T) (r : R) (q : nat) :=
  (\sum_(1 <= p < q.+1) (r ^+ p.-1)%:E *
    @ho_scaled_norm R T (ho_jet_metric R m k p)
      (@ContinuousMultilinear.norm R p X Y (inner_norm hX) (inner_norm hY) GX GY)
      (regularity_jet hY (Bo b r) f p : T -> ho_jet_metric R m k p)
      (B b (r / 4)) r (1 / 2))%E.

(** Source for [mk2_6_31_original_ball_sumE]: the concluding
    rescaling in the proof of Lemma 6.31, p. 29. Differentiating
    on the half-radius domain gives the same jets inside it. *)
Lemma mk2_6_31_original_ball_sumE (f : X -> Y) (b : T) (r : R) (q : nat) :
  0 < r -> (forall j, norm_class GX GY (Bo b r) f j) ->
  mk2_6_31_quarter_sum f b (r / 2) q = mk2_6_31_original_ball_sum f b r q.
Proof.
move=> hr hf.
have hHalf (s : R) : 0 < s -> s / 2 < s.
  by move=> hs; rewrite ltr_pdivrMr ?ltr0n // mulr_natr mulr2n ltrDl.
have hRho : 0 < r / 2 by rewrite divr_gt0 ?ltr0n.
have hSub : Bo b (r / 2) `<=` Bo b r.
  by move=> x hx; exact: lt_trans hx (hHalf r hr).
have hFsmall j : norm_class GX GY (Bo b (r / 2)) f j.
  exact: (norm_class_open_restriction hSub (ho_open_ball_interior (r := r / 2)) (hf j)).
have er : 2 * (r / 2) = r by rewrite mulrCA mulfV ?pnatr_eq0 // mulr1.
have eq : (r / 2) / 2 = r / 4 by field; rewrite ?pnatr_eq0 ?gt_eqF ?ltr0n.
rewrite /mk2_6_31_quarter_sum /mk2_6_31_original_ball_sum er eq.
apply: eq_bigr=> p _.
apply: (congr1 (fun v : \bar R => ((r ^+ p.-1)%:E * v)%E)).
have hJets (x : T) : B b (r / 4) x ->
    regularity_jet hY (Bo b (r / 2)) f p x = regularity_jet hY (Bo b r) f p x.
  move=> hx.
  have hs : Bo b (r / 2) x.
    by move: hx; rewrite -eq=> hx; exact: le_lt_trans hx (hHalf (r / 2) hRho).
  have hh := regularity_jet_actual (hf p) (hSub x hs).
  have hvs := regularity_jet_actual (hFsmall p) hs.
  pose ZY j := @ContinuousMultilinear.space R j X Y (inner_norm hX) (inner_norm hY) GX GY.
  pose evY j := @ContinuousMultilinear.evaluation R j X Y (inner_norm hX) (inner_norm hY) GX GY.
  pose ZNY j := @ContinuousMultilinear.norm R j X Y (inner_norm hX) (inner_norm hY) GX GY.
  pose hZY j := @ContinuousMultilinear.laws R j X Y (inner_norm hX) (inner_norm hY) GX GY.
  have hR := (@norm_higher_differential_open_restriction R X Y
    (inner_norm hX) (inner_norm hY) GX GY ZY evY ZNY hZY
    p (Bo b r) (Bo b (r / 2)) f hSub
    (ho_open_ball_interior (b := b) (r := r / 2)) x hs _).1 hh.
  exact: (norm_higher_differential_unique GX GY hZY hvs hR).
have hHolder :
    holder_constant (B b (r / 4))
      (regularity_jet hY (Bo b (r / 2)) f p : T -> ho_jet_metric R m k p) (1 / 2) =
    holder_constant (B b (r / 4))
      (regularity_jet hY (Bo b r) f p : T -> ho_jet_metric R m k p) (1 / 2).
  apply/eqP; rewrite eq_le; apply/andP; split;
    apply: holder_constant_compare=> c [hc hBound]; split=> // x y hx hy.
  - by rewrite !hJets //; exact: hBound.
  - by rewrite -!hJets //; exact: hBound.
rewrite /ho_scaled_norm hHolder.
congr (_ + _)%E; congr ereal_sup; apply: funext=> z; apply: propext.
by split=> [[x hx <-] | [x hx <-]]; exists x=> //; rewrite hJets.
Qed.

(** Source for [mk2_6_31]: Lemma 6.31, p. 29, stated with the
    zero Euler–Lagrange distribution and the derivative sum on
    the original domain. The constants are independent of the
    particular solution and radius. *)
Theorem mk2_6_31 (G : H -> R^o) (dG : H -> Hom H R^o)
    (Hess : H -> S_m H R^o 2) (lam : R) :
  (0 < m)%N -> 0 < lam -> lam < 1 ->
  (forall j, norm_class GH GS setT G j) ->
  (forall s, has_norm_differential NH NS setT G s (dG s)) ->
  (forall s u, exists L : Hom H R^o,
    has_norm_differential NH NS setT (fun t => dG t u) s L /\
    forall v, L v = Hess s [tuple u; v]) ->
  (forall s t, lam * NH t ^+ 2 <= elliptic_form_value (Hess s) t t <=
    lam^-1 * NH t ^+ 2) ->
  exists eta0 : R, 0 < eta0 /\ eta0 < 1 /\
  forall q, (2 <= q)%N ->
  exists Gamma : R,
  forall (f : X -> Y) (b : T) (r eta : R), 0 < r -> eta <= eta0 ->
  let U := Bo b r in
  forall (hU : forall x, U x -> norm_domain_interior (inner_norm hX) U x),
    (forall j, norm_class GX GY U f j) ->
    @mk2_6_2_L_action R m k U hU U dG (D U f) 0 ->
    (@ho_scaled_norm R T TH NH (D U f) U r (1 / 2) <= eta%:E)%E ->
    (mk2_6_31_original_ball_sum f b r q <= (Gamma * eta)%:E)%E.
Proof.
move=> hm hlam hlam1 hG hdG hHess hBounds.
have [eta0 [h0 [h1 hEst]]] := @mk2_6_31_schauder_estimate G dG Hess lam
  hm hlam hlam1 hG hdG hHess hBounds.
exists eta0; split=> //; split=> // q hq.
have [Gamma hApply] := hEst q hq.
exists Gamma=> f b r eta hr heta /= hU hf hAction hInitial.
rewrite -(@mk2_6_31_original_ball_sumE f b r q hr hf).
exact: (hApply f b r eta hr heta hf
  (@mk2_6_31_zero_distribution_equation (Bo b r) hU f dG hAction) hInitial).
Qed.

End HomogeneousIntegrand.
