(** Federer (1969), 4.3.1, p. 437: the forms B(y,rho) ^ Omega and the
    Lebesgue points used to define the slices <T,f,y>.

    "Letting Y_1, ..., Y_n be the standard coordinate functions on R^n
    we abbreviate Omega = DY_1 ^ ... ^ DY_n in E^n(R^n)."  For y in
    R^n and rho > 0 the form B(y,rho) ^ Omega is Omega on the closed
    ball B(y,rho) and 0 elsewhere; it is a bounded Baire form, so
    4.3.1, p. 435, applies to it.  If L^n ^ xi = Q in F_n(R^n), then
    integral <xi, B(y,rho) ^ Omega> dL^n is the integral of <xi, Omega>
    over B(y,rho), and by 2.9.8, p. 156, its quotient by
    L^n(B(y,rho)) = alpha(n) rho^n (2.7.16, p. 135) tends to
    <xi(y), Omega> as rho -> 0+, for L^n almost all y. *)
From mathcomp Require Import all_boot all_order all_algebra boolp functions
  classical_sets reals constructive_ereal topology.
From Federer Require Import Hom RealNormUP NormMetric NormDifferentialUP
  NormOpenDomainLaws InnerNorm InnerMetric HilbertFormCompactness
  GrassmannAbbreviations EuclideanInnerProduct ExteriorGrading
  AlternatingForms AlternatingPairing PairingLinear CovectorProducts
  ExteriorDeterminant EuclideanCoordinateForms
  CurrentDomain CurrentSpaces CurrentCoefficientNorms
  CurrentMultivectorDual MultivectorDualUP MultivectorDualSealed
  CurrentDensityAction FlatCurrentsUP
  CompactSummableFieldUP CompactSummableFieldSealed CompactSummableFieldLaws
  EuclideanLebesgueDimensions EuclideanDistributionMeasureContext
  EuclideanBallVolume EuclideanClosedBallVolume
  BaireFunctions ClosedCharacteristicBaire BairePostcomposition
  NormMetricScaleContinuity MetricClosedBalls CharacteristicFunctionUP
  MeasureUP MeasureBasic MeasureAlmostUP MeasureAlmostBasic
  MeasurableFunctionUP MeasureIntegralUP SummableRealFunctionUP
  MeasureIntegralUniqueness MeasureSubsetIntegral HomogeneousAnnulusPolar
  PartialFunctionUP ExtendedRealOrderTopology LocalAbsoluteIntegrability
  SummablePrimitiveDifferentiation MeasureDerivationContext
  CenteredBallRelations CoveringRelationLimits MeasureMeanFunction
  MeasureDifferentiation BallIntegralQuotientLimitUP
  CoveringBallIntegralQuotientLimit CurrentLipschitzLebesgueActionLebesguePoints
  RealMetricBackground ComassUP Comass TopExteriorNorm
  CurrentSimpleVectorEuclideanNorm EuclideanTopCurrentMass ExteriorFrameUnitNorm
  ExteriorNorm CurrentZeroCovectorMaps CurrentDiracDensity GradedComponents
  SimpleZeroDegree ExteriorAlgebra ExteriorPowers FiniteExteriorPowers
  ExteriorQuotient FiniteCoordinates AlternatingZero MapSliceTopAction.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section MapSliceVolumeForm.
Variable R:realType.
Hypothesis h2:(1+1:R)!=0.
Variable n:nat.
Local Notation Y:=(R_n R n).

(** Source for [map_slice_volume_form]: "Letting Y_1, ..., Y_n be the
    standard coordinate functions on R^n we abbreviate Omega = DY_1 ^
    ... ^ DY_n in E^n(R^n)", Federer 4.3.1, p. 437.  Definition: the
    constant value of Omega, the product of the coordinate covectors
    DY_i of 4.1.6, p. 351. *)
Definition map_slice_volume_form:A_m Y R^o n:=
  @omega_lambda R h2 Y n (@euclidean_coordinate_form R n) n (Lambda_top n).

End MapSliceVolumeForm.

(** Source for [map_slice_volume_form_comass]: ||Omega|| <= 1 for
    Omega = DY_1 ^ ... ^ DY_n, Federer 4.3.1, p. 437, by 1.8.1, p. 38:
    every n-vector of R^n is c e_1 ^ ... ^ e_n, with |c| its norm and
    c its pairing with Omega.  Supporting lemma (the case n = 0 uses
    the scalar unit). *)
Lemma map_slice_volume_form_comass (R:realType) (h2:(1+1:R)!=0) n:
  @current_form_comass R h2 n n (map_slice_volume_form h2 n)<=1.
Proof.
have hDual:=@euclidean_coordinate_products_dual R h2 n n (Lambda_top n)
  (Lambda_top n).
rewrite eqxx in hDual.
case:n hDual=>[|j] hDual.
- have hUnit:e_lambda (@coordinate_basis R 0) (ord_tuple 0)=
      @current_scalar_multivector_unit R 0.
    apply:val_inj.
    change (component_val (e_lambda (@coordinate_basis R 0) (ord_tuple 0))=
      component_val (@current_scalar_multivector_unit R 0)).
    by rewrite (tuple0 (ord_tuple 0)) e_lambdaE
      /current_scalar_multivector_unit zeroth_inclusion_val /exterior_scalar
      scale1r /= ?exterior_word_nil.
  change (pairing (e_lambda (@coordinate_basis R 0) (ord_tuple 0))
    (map_slice_volume_form h2 0) = 1) in hDual.
  rewrite hUnit current_scalar_multivector_unit_pairing in hDual.
  rewrite (@current_zero_form_coefficient_norm R h2 0%N).
  change (`|zero_form_value (map_slice_volume_form h2 0)|<=1).
  by rewrite hDual normr1.
- pose B:=@euclidean_inner_product R j.+1.
  pose hB:=@euclidean_inner_productP R j.+1.
  pose e:=@coordinate_basis R j.+1.
  pose he:=@coordinate_basisP R j.+1.
  pose u:=e_lambda e (ord_tuple j.+1).
  have hk:=@comassP R h2 (R_n R j.+1) B hB j.+1 e he j.+1 (ltn0Sn j)
    (map_slice_volume_form h2 j.+1).
  change (@comass R h2 (R_n R j.+1) B hB j.+1 e he j.+1 (ltn0Sn j)
    (map_slice_volume_form h2 j.+1)<=1).
  apply:(comass_least_upper_bound hk)=>x [_ hx].
  have hu:u!=0.
    by rewrite -(exterior_norm_eq0 h2 hB) /u
      (@euclidean_top_product_unit_norm R h2 j.+1) oner_eq0.
  have[c hc]:=@nonzero_top_vector_spans R h2 (R_n R j.+1) j.+1 e he u hu x.
  rewrite hc -current_top_vector_euclidean_norm
    (real_seminorm_scale (@current_vector_mass_real_norm R h2 j.+1 j.+1).1)
    euclidean_top_current_vector_mass_one mulr1 in hx.
  rewrite hc -pairing_leftE linearZ pairing_leftE.
  change (c*pairing u (map_slice_volume_form h2 j.+1)<=1).
  rewrite hDual mulr1.
  exact:le_trans (ler_norm c) hx.
Qed.

Section MapSliceBallForm.
Variable R:realType.
Hypothesis h2:(1+1:R)!=0.
Variable n:nat.
Local Notation Y:=(R_n R n).
Local Notation NY:=(inner_norm (@euclidean_inner_productP R n)).
Local Notation hNY:=(inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation YT:=(real_norm_metric_space hNY).
Local Notation V:=(exterior_power Y n).
Local Notation VN:=(@current_vector_mass R h2 n n).
Local Notation hVN:=(@current_vector_mass_real_norm R h2 n n).
Local Notation A:=(A_m Y R^o n).
Local Notation AN:=(@current_form_comass R h2 n n).
Local Notation hAN:=(@current_form_comass_real_norm R h2 n n).
Local Notation Leb:=(@euclidean_lebesgue_measure R n).
Local Notation hLeb:=(euclidean_lebesgue_is_measure R n).
Local Notation WA:=(@CompactSummableField.space R YT V VN hVN Leb hLeb).
Local Notation value:=(@compact_summable_field_value R YT V VN hVN Leb hLeb).
Local Notation alpha:=(euclidean_unit_ball_volume R n).
Local Notation ball y r:=(@metric_closed_ball R [the metricType R of YT] y r).

Local Notation Omega:=(map_slice_volume_form h2 n).

(** Source for [map_slice_ball_form]: the form B(y,rho) ^ Omega in
    "T restricted f^# [B(y,rho) ^ Omega]", Federer 4.3.1, p. 437.
    Definition: Omega on the closed ball B(y,rho), 0 elsewhere. *)
Definition map_slice_ball_form (y:Y) (r:R) (z:Y):A:=
  if pselect (ball y r z) then Omega else 0.

(** Source for [map_slice_ball_form_bound]: ||B(y,rho) ^ Omega|| <=
    ||Omega|| everywhere, Federer 4.3.1, p. 437.  Supporting lemma. *)
Lemma map_slice_ball_form_bound (y:Y) (r:R) (z:Y):
  AN (map_slice_ball_form y r z)<=AN Omega.
Proof.
rewrite /map_slice_ball_form;case:pselect=>hz;first exact:lexx.
rewrite (real_seminorm_zero hAN.1).
exact:(real_seminorm_nonnegative hAN.1).
Qed.

(** Source for [map_slice_ball_form_baire]: B(y,rho) ^ Omega is a
    bounded Baire form, so that T restricted f^# [B(y,rho) ^ Omega] is
    defined by 4.3.1, p. 435; Federer 4.3.1, p. 437, with 2.2.15,
    p. 70.  Supporting lemma. *)
Lemma map_slice_ball_form_baire (y:Y) (r:R):
  is_map_slice_bounded_baire_form h2 (map_slice_ball_form y r).
Proof.
split;last first.
  exists (AN Omega);split;first exact:(real_seminorm_nonnegative hAN.1).
  exact:map_slice_ball_form_bound.
pose chi:=fun z:YT=>(if pselect (ball y r z) then 1 else 0:real_line_metric R).
have hChar:is_characteristic_function (ball y r) chi.
  by constructor=>z hz;rewrite /chi;case:pselect.
have hChi:=@closed_characteristic_baire R [the metricType R of YT] (ball y r)
  chi (@metric_closed_ball_closed R [the metricType R of YT] y r) hChar.
have hPost:=@baire_continuous_postcomposition R YT (real_line_metric R)
  (real_norm_metric_space hAN) (fun c=>(c*:Omega:real_norm_metric_space hAN))
  (@real_norm_metric_scalar_orbit_continuous R A AN hAN Omega) chi hChi.
have->:(fun z:YT=>(map_slice_ball_form y r z:real_norm_metric_space hAN))=
    (fun z=>chi z*:Omega).
  apply:funext=>z;rewrite /map_slice_ball_form /chi.
  by case:pselect=>hz;rewrite ?scale1r ?scale0r.
exact:hPost.
Qed.

(** Source for [map_slice_ball_volume]: L^n(B(y,rho)) = alpha(n)
    rho^n, Federer 2.7.16, p. 135, used for the normalisation
    alpha(n) rho^n in 4.3.1, p. 437.  Supporting lemma. *)
Lemma map_slice_ball_volume (y:Y) (r:R):0<=r->
  Leb (ball y r)=(alpha*r^+n)%:E.
Proof.
move=>hr.
exact:(@euclidean_closed_ball_normalized_volume R n
  (y:inner_metric_space (@euclidean_inner_productP R n)) r hr).
Qed.

(** Source for [map_slice_ball_pairing]: <xi(z), [B(y,rho) ^
    Omega](z)> is <xi(z), Omega> on B(y,rho) and 0 elsewhere, Federer
    4.3.1, p. 437.  Supporting lemma. *)
Lemma map_slice_ball_pairing (f:WA) (y:Y) (r:R):
  (fun z=>pairing (value f z) (map_slice_ball_form y r z))=
    (fun z=>if pselect (ball y r z) then pairing (value f z) Omega else 0).
Proof.
apply:funext=>z;rewrite /map_slice_ball_form;case:pselect=>hz//.
by rewrite -pairing_rightE raddf0.
Qed.

(** Source for [map_slice_ball_subset_integral]: if f#(T restricted
    psi) = L^n ^ xi, then integral <xi, B(y,rho) ^ Omega> dL^n =
    integral over B(y,rho) of <xi, Omega> dL^n, Federer 4.3.1, p. 437.
    Supporting lemma. *)
Lemma map_slice_ball_subset_integral (Q:@current_space R h2 n (fun _:Y=>True)
      (fun (y:Y) (_:True)=>norm_full_domain_interior NY y) n)
    (f:WA) (y:Y) (r:R):
  @is_current_density_action R h2 n n Leb (value f) Q->
  is_measure_subset_integral Leb (ball y r)
    (real_total_integrand (fun z=>pairing (value f z) Omega))
    (map_slice_top_action Q (map_slice_ball_form y r))%:E.
Proof.
move=>hf.
have h:=@map_slice_top_action_integral R h2 n Q (map_slice_ball_form y r) f
  (map_slice_ball_form_baire y r) hf.
rewrite map_slice_ball_pairing in h.
exact:(pselect_cutoff_subset_integral _ _ _ _).1 h.
Qed.

(** Source for [map_slice_ball_mean_limit]: "For each psi the above
    limit equals lim_(rho -> 0+) integral_(B(y,rho)) <xi_psi, Omega>
    dL^n / [alpha(n) rho^n] = <xi_psi(y), Y_1 ^ ... ^ Y_n> for L^n
    almost all y, according to 2.9.8", Federer 4.3.1, p. 437.
    Supporting theorem: for every L^n summable n-vectorfield xi and
    L^n almost all y, the means over B(y,rho) of <xi, Omega> converge
    to <xi(y), Omega>. *)
Theorem map_slice_ball_mean_limit (f:WA):
  measure_almost_everywhere Leb [set y:YT|forall eta:R,0<eta->
    exists d:R,0<d /\ forall r:R,0<r->r<d->forall J:R,
      is_measure_subset_integral Leb (ball y r)
        (real_total_integrand (fun z=>pairing (value f z) Omega)) J%:E->
      `|J/(alpha*r^+n)-pairing (value f y) Omega|<eta].
Proof.
pose g:=real_total_integrand (fun z:YT=>pairing (value f z) Omega).
have hCtx:=@current_lipschitz_lebesgue_action_derivation_context R n.
have hConst:is_map_slice_bounded_baire_form h2 (fun _:Y=>Omega).
  split.
    apply:continuous_baire_function=>z.
    exact:cst_continuous.
  exists (AN Omega);split=>//;exact:(real_seminorm_nonnegative hAN.1).
have[c [hc _]]:=@map_slice_density_pairing_integral R h2 n f (fun _=>Omega)
  (AN Omega) hConst.1 (real_seminorm_nonnegative hAN.1 Omega) (fun _=>lexx _).
have hSum:is_measure_summable Leb g by exists c.
have hLoc:=@summable_locally_absolutely_integrable R [the metricType R of YT]
  Leb hLeb g hSum.
have hMean:=@federer_2_9_8 R [the metricType R of YT] Leb
  (@centered_closed_ball_relation R [the metricType R of YT]) g hCtx hc.1 hLoc.
have hAlpha:=(euclidean_unit_ball_volumeE R n).2.
apply:(measure_almost_everywhere_mono hLeb _ hMean)=>y [v [hv hgv]].
have hvE:v=(pairing (value f y) Omega)%:E.
  by move:hgv;rewrite /g real_total_integrand_graph=>->.
rewrite hvE in hv.
have hMass r:0<r->exists mass:R,Leb (ball y r)=mass%:E /\ 0<mass.
  move=>hr;exists (alpha*r^+n);split;first exact:map_slice_ball_volume (ltW hr).
  by apply:mulr_gt0=>//;exact:exprn_gt0.
have hInt r:0<r->exists J:R,is_measure_subset_integral Leb (ball y r) g J%:E.
  move=>_;have hB:=map_slice_ball_form_baire y r.
  have[J [hJ _]]:=@map_slice_density_pairing_integral R h2 n f
    (map_slice_ball_form y r) (AN Omega) hB.1
    (real_seminorm_nonnegative hAN.1 Omega) (map_slice_ball_form_bound y r).
  exists J;rewrite map_slice_ball_pairing in hJ.
  exact:(pselect_cutoff_subset_integral _ _ _ _).1 hJ.
have hLim:=@covering_ball_integral_quotient_limit R [the metricType R of YT]
  Leb g y _ hMass hInt hv.
move=>eta heta;have[d [hd hSmall]]:=hLim eta heta.
exists d;split=>// r hr hrd J hJ.
have[J' [mass [hmass [_ [hJ' hq]]]]]:=hSmall r hr hrd.
have->:J=J'.
  by case:(measure_integral_unique hJ hJ').
have->:alpha*r^+n=mass.
  by move:hmass;rewrite map_slice_ball_volume ?(ltW hr)//;case.
exact:hq.
Qed.
(** Source for [map_slice_ball_form_unit]: ||[B(y,rho) ^ Omega](z)||
    <= 1, Federer 4.3.1, p. 437.  Supporting lemma. *)
Lemma map_slice_ball_form_unit (y:Y) (r:R) (z:Y):
  AN (map_slice_ball_form y r z)<=1.
Proof.
exact:le_trans (map_slice_ball_form_bound y r z)
  (map_slice_volume_form_comass h2 n).
Qed.
End MapSliceBallForm.
