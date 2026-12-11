(** Federer (1969), 5.2.3, pp. 536–537: the homogeneous
    gradient estimate for a smooth solution of a constant
    strongly elliptic system, as used in 5.2.5, p. 538. *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets
  reals constructive_ereal topology lra ring.
From Federer Require Import Hom Bilinear InnerProductUP InnerNorm InnerMetric HilbertFormCompactness
  RealNormUP NormMetric GrassmannAbbreviations EuclideanInnerProduct EuclideanHomInnerCharts
  EuclideanDistributionMeasureContext EuclideanLebesgueDimensions
  NormRegularity NormRegularityOperations NormRegularityBilinear NormClassOneUP
  NormDifferentialUP NormDifferentialLocal NormDifferentialLocalAgreement NormOpenDomainLaws
  NormClassOneDirectionalField NormHigherCurveDerivativeUP
  SmoothCompactSet CompactSupportFunctionUP CurrentMapDifferential
  SymmetricForms SymmetricOperatorNorm MeasureUP MeasureIntegralUP MeasureSubsetIntegral
  MeasureIntegralComparison RealTotalCharacteristicBounds RealSubsetIntegralGraph TotalScalarCutoff
  SummableRealFunctionUP SummableRealArithmetic EllipticSystemForms EllipticTestExtension
  EllipticCutoffIdentity
  ConstantEllipticHarmonic.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section HomogeneousEstimate.
Variable R : realType.
Variables m k : nat.
Local Notation X := (R_n R m).
Local Notation Y := (R_n R k).
Local Notation H := (Hom X Y).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation hY := (@euclidean_inner_productP R k).
Local Notation hH := (@euclidean_hom_inner_productP R m k).
Local Notation NX := (inner_norm hX).
Local Notation NY := (inner_norm hY).
Local Notation N := (inner_norm hH).
Local Notation GX := (inner_norm_real_norm hX).
Local Notation GY := (inner_norm_real_norm hY).
Local Notation GH := (inner_norm_real_norm hH).
Local Notation GR := (@scalar_absolute_value_norm R).
Local Notation NR := (fun a : R^o => (`|a|)%R).
Local Notation T := (inner_metric_space hX).
Local Notation NT := (real_norm_metric_space GX).
Local Notation mu := (@euclidean_lebesgue_measure R m).
Variable U : set X.
Local Notation S := [set x : T | U x].
Variable A : S_m H R^o 2.
Variables c M : R.
Hypothesis hM0 : 0 <= M.
Hypothesis hM : (symmetric_operator_norm GH.1 NR A <= M%:E)%E.
Hypothesis hStrong : is_strong_ellipticity_bound A c.
Variable f : X -> Y.
Hypothesis hHarmonic : is_constant_elliptic_harmonic U A f.
Variable b : X.
Variables r rho : R.
Local Notation Br := [set x : T | NX (x - b) < r].
Local Notation BR := [set x : T | NX (x - b) < rho].
Hypothesis hGap : r < rho.
Hypothesis hBR : BR `<=` S.
Local Notation Df := (@current_map_differential R m k U f).
Local Notation valA := (elliptic_form_value A).
Local Notation I := (fun (g : T -> R) (q : R) =>
  is_measure_integral mu (real_total_integrand g) q%:E).
Local Notation Isub := (fun (B : set T) (g : T -> R) (q : R) =>
  is_measure_subset_integral mu B (real_total_integrand g) q%:E).
Local Notation fm := (fun x : T => NY (f x) ^+ 2).
Local Notation gm := (fun x : T => N (Df x) ^+ 2).
Variables a p : R.
Hypothesis ha0 : 0 <= a.
Hypothesis hp0 : 0 <= p.
Hypothesis ha : Isub Br gm (a ^+ 2).
Hypothesis hp : Isub BR fm (p ^+ 2).

(** Source for [elliptic_homogeneous_energy_argument]: the
    weak equation with test phi²f makes the energy of phi f
    equal to the energy of (D phi)f, Federer 5.2.3, p. 536.
    Apply strong ellipticity and the exact cutoff slope. *)
Theorem elliptic_homogeneous_energy_argument (phi : X -> R^o) (L : R) (P : X -> H) :
  norm_class_all_orders GX GR setT phi ->
  (forall x, NX (x - b) <= r -> phi x = 1) ->
  @compact NT (@real_function_support R NT phi) ->
  @real_function_support R NT phi `<=` [set x | NX (x - b) < rho] ->
  0 <= L ->
  (forall x, ~ BR x -> P x = 0) ->
  (forall x, S x -> N (P x) <= L * NY (f x)) ->
  (forall x, S x ->
    @current_map_differential R m k U (fun y => phi y *: f y) x =
      P x + phi x *: Df x /\
    @current_map_differential R m k U (fun y => (phi y ^+ 2) *: f y) x =
      (2 * phi x) *: P x + (phi x ^+ 2) *: Df x) ->
  Num.sqrt c * a <= Num.sqrt M * L * p.
Proof.
move=> hPhi hOne hK hSupp hL hP0 hPBound hDerivs.
pose hm := euclidean_lebesgue_is_measure R m.
have [hF hWeak] := hHarmonic.
have [hc hElliptic] := hStrong.
pose K := @real_function_support R NT phi.
have hKInner := continuous_compact
  (continuous_subspaceT (@euclidean_distribution_norm_to_inner R m)) hK.
change (@compact T ((fun x : X => x) @` K)) in hKInner.
rewrite image_id in hKInner.
have hOff x : ~ K x -> phi x = 0 := @real_function_zero_off_support R NT phi x.
have hU (x : X) (hx : U x) : norm_domain_interior NX U x :=
  (@norm_class_continuous R X Y NX NY GX GY U f 0%N (hF 0%N) x hx).1.
have hPhiU j := @norm_class_open_restriction R X R^o NX NR GX GR setT U
  phi j (fun _ _ => Logic.I) hU (hPhi j).
pose F x := phi x *: f x.
pose G x := (phi x ^+ 2) *: f x.
have hFClass : norm_class_all_orders GX GY U F.
  move=> j; exact: norm_class_scalar_product (hPhiU j) (hF j).
have hGClass : norm_class_all_orders GX GY U G.
  move=> j.
  have hSq : norm_class GX GR U (fun x => phi x ^+ 2) j.
    have he : (fun x => phi x ^+ 2) = (fun x => phi x *: phi x).
      by apply: funext=> x; rewrite expr2.
    rewrite he; exact: norm_class_scalar_product (hPhiU j) (hPhiU j).
  exact: norm_class_scalar_product hSq (hF j).
have hKU : K `<=` U by move=> x hx; exact: @hBR x (@hSupp x hx).
have hTestF : is_elliptic_system_test U F.
  split; first exact: hFClass.
  exists K; split=> //; split=> // x hx.
  by rewrite /F hOff // scale0r.
have hTestG : is_elliptic_system_test U G.
  split; first exact: hGClass.
  exists K; split=> //; split=> // x hx.
  by rewrite /G hOff // expr0n // scale0r.
pose DF := @current_map_differential R m k U F.
pose DG := @current_map_differential R m k U G.
pose D0 := @current_map_differential R m k setT F.
have hTestWhole := elliptic_test_whole_extension hTestF.
have [hAgree hD0Off] := elliptic_test_restricted_gradient hTestF.
have [e [s [hE0 [hS0 hCoercive]]]] := hElliptic F hTestWhole.
have hE0' : I (fun x => valA (D0 x) (D0 x)) e.
  exact: (@real_subset_integral_total R T mu setT _ _ e%:E
    (fun _ _ => erefl _) (fun _ h => False_rect _ (h Logic.I))).1 hE0.
have hS0' : I (fun x => N (D0 x) ^+ 2) s.
  exact: (@real_subset_integral_total R T mu setT _ _ s%:E
    (fun _ _ => erefl _) (fun _ h => False_rect _ (h Logic.I))).1 hS0.
have hE : Isub S (fun x => valA (DF x) (DF x)) e.
  apply: (@real_subset_integral_total R T mu S
    (fun x => valA (DF x) (DF x)) (fun x => valA (D0 x) (D0 x)) e%:E _ _).2 hE0'.
  - by move=> x hx; rewrite /D0 /DF (hAgree x hx).
  - by move=> x hx; rewrite /D0 (hD0Off x hx) (bil0l (elliptic_form_symmetric_bilinear A).1).
have hS : Isub S (fun x => N (DF x) ^+ 2) s.
  apply: (@real_subset_integral_total R T mu S
    (fun x => N (DF x) ^+ 2) (fun x => N (D0 x) ^+ 2) s%:E _ _).2 hS0'.
  - by move=> x hx; rewrite /D0 /DF (hAgree x hx).
  - by move=> x hx; rewrite /D0 (hD0Off x hx) inner_norm0 expr0n.
have hWeakG : Isub S (fun x => valA (Df x) (DG x)) 0 := hWeak G hTestG.
have cut B j q : Isub B j q -> I (total_scalar_cutoff B j) q.
  exact: (@real_subset_integral_total R T mu B j (total_scalar_cutoff B j) q%:E
    (fun x hx => total_scalar_cutoff_on j hx) (fun x hx => total_scalar_cutoff_off j hx)).1.
have hEnergyCut := cut _ _ _ hE.
have hWeakCut := cut _ _ _ hWeakG.
have hDiff := real_total_integral_subtract hm hEnergyCut hWeakCut.
have hPEq : (fun x => total_scalar_cutoff S (fun z => valA (DF z) (DF z)) x -
      total_scalar_cutoff S (fun z => valA (Df z) (DG z)) x) =
    total_scalar_cutoff S (fun x => valA (P x) (P x)).
  apply: funext=> x.
  case: (pselect (S x))=> hx.
  - rewrite !total_scalar_cutoff_on //.
    have [hDF hDG] := hDerivs x hx.
    by rewrite /DF /DG /F /G hDF hDG elliptic_cutoff_energy_identity addrK.
  - by rewrite !total_scalar_cutoff_off // subrr.
rewrite hPEq subr0 in hDiff.
have hPEstimate : e <= M * L ^+ 2 * p ^+ 2.
  have hFUpper := real_total_integral_scale hm (M * L ^+ 2) (cut _ _ _ hp).
  have hPoint (x : T) : total_scalar_cutoff S (fun y => valA (P y) (P y)) x <=
      M * L ^+ 2 * total_scalar_cutoff BR fm x.
    case: (pselect (BR x))=> hx.
    - rewrite (total_scalar_cutoff_on _ (@hBR x hx)) (total_scalar_cutoff_on _ hx).
      have hPN := inner_norm_nonnegative hH (P x).
      have hPR := mulr_ge0 hL (inner_norm_nonnegative hY (f x)).
      have hPSq : (N (P x)) ^+ 2 <= (L * NY (f x)) ^+ 2.
        by rewrite (ler_sqr hPN hPR); exact: (hPBound x (@hBR x hx)).
      have hEnergyB := @elliptic_form_value_bound R H N GH A M hM (P x) (P x).
      have hB := le_trans (ler_norm _) hEnergyB.
      rewrite -mulrA -expr2 in hB.
      have hUpper := ler_wpM2l hM0 hPSq.
      rewrite exprMn (mulrA M (L ^+ 2) (NY (f x) ^+ 2)) in hUpper.
      exact: le_trans hB hUpper.
    - rewrite (total_scalar_cutoff_off fm hx) mulr0.
      case: (pselect (S x))=> hxU.
      + by rewrite (total_scalar_cutoff_on _ hxU) (hP0 x hx) (bil0l (elliptic_form_symmetric_bilinear A).1).
      + by rewrite (total_scalar_cutoff_off _ hxU).
  have hLe := @measure_integral_monotone R T mu hm _ _ _ _ hDiff hFUpper
    (@real_total_pointwise_order_almost R T mu hm _ _ hPoint).
  by move: hLe; rewrite lee_fin.
have hLower : a ^+ 2 <= s.
  have hGradPoint (x : T) : total_scalar_cutoff Br gm x <=
      total_scalar_cutoff S (fun y => N (DF y) ^+ 2) x.
    case: (pselect (Br x))=> hx.
    - have hxR : BR x := lt_trans hx hGap.
      have hxU := @hBR x hxR.
      rewrite (total_scalar_cutoff_on _ hx) (total_scalar_cutoff_on _ hxU).
      have [delta [hDelta hLocal]] := @norm_open_ball_domain_interior R X NX GX b r x hx.
      have hDF : DF x = Df x.
        apply: current_map_differential_unique.
        apply: (@norm_differential_local_agreement R X Y NX NY GX U U f F x (Df x) delta) => //.
        + move=> z hz _; by rewrite /F (hOne _ (ltW (hLocal z hz))) scale1r.
        + exact: (@current_map_differential_actual R m k U f hF x hxU).
      by rewrite hDF.
    - rewrite (total_scalar_cutoff_off gm hx).
      case: (pselect (S x))=> hxU.
      + rewrite (total_scalar_cutoff_on _ hxU); exact: sqr_ge0.
      + by rewrite (total_scalar_cutoff_off _ hxU).
  have hLe := @measure_integral_monotone R T mu hm _ _ _ _ (cut _ _ _ ha) (cut _ _ _ hS)
    (@real_total_pointwise_order_almost R T mu hm _ _ hGradPoint).
  by move: hLe; rewrite lee_fin.
have hBound : c * a ^+ 2 <= M * L ^+ 2 * p ^+ 2 :=
  le_trans (ler_wpM2l (ltW hc) hLower) (le_trans hCoercive hPEstimate).
have hCL : 0 <= Num.sqrt c * a := mulr_ge0 (sqrtr_ge0 _) ha0.
have hCR : 0 <= Num.sqrt M * L * p := mulr_ge0 (mulr_ge0 (sqrtr_ge0 _) hL) hp0.
rewrite -(ler_sqr hCL hCR) !exprMn (sqr_sqrtr (ltW hc)) (sqr_sqrtr hM0).
exact: hBound.
Qed.
End HomogeneousEstimate.
