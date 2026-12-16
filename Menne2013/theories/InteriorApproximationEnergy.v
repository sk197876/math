(** Menne (2013), first reduction in Theorem 3.4, p. 723.
    The weak equation for the chosen approximation gives the
    energy inequality for its zero-trace Dirichlet correction. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal topology ring.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct EuclideanHomInnerCharts
  EuclideanLebesgueDimensions EuclideanRankOneInner FiniteCoordinates HomCompositionDeterminant Hom
  InnerNorm InnerMetric HilbertFormCompactness RealMetricBackground BorelFunctionUP
  SymmetricForms SymmetricOperatorNorm EllipticSystemForms FiniteNormMetricPolish
  EllipticTestExtension CurrentMapDifferential MeasurableTotalBasic MeasureIntegralAlmostEquality
  InnerProductUP InnerNormInequalities Bilinear BilinearNegation RealNormUP NormMetric
  MeasureUP MeasureRestriction MeasureIntegralUP MeasureIntegralGraphEquivalence MeasureIntegralUniqueness
  MeasureIntegralComparison MeasureAlmostUP MeasureAlmostBasic AdmissibleDeformationRectifiableRestriction
  MeasurableFunctionUP PartialFunctionBasic SummableRealFunctionUP SummableRealArithmetic
  PartialExtendedOrderLoci RadialHolderExtensionPolar.
From Giusti2003 Require Import BoundaryDivergenceCoefficientFlux BoundaryVolumeLoad
  BoundaryMeasurableScalarProduct BoundarySmoothTestMoments.
From Menne2013 Require Import InteriorDirichletStability.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section InteriorApproximationEnergy.
Variables (R : realType) (m k : nat).
Local Notation X := (R_n R m).
Local Notation Y := (R_n R k).
Local Notation H := (Hom X Y).
Local Notation A := (S_m H R^o 2).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation hH := (@euclidean_hom_inner_productP R m k).
Local Notation N := (inner_norm hH).
Local Notation hN := (inner_norm_real_norm hH).
Local Notation HT := (inner_metric_space hH).
Local Notation T := (inner_metric_space hX).
Local Notation RT := (real_line_metric R).
Local Notation ex := (@coordinate_basis R m).
Local Notation ey := (@coordinate_basis R k).
Local Notation dot := (@euclidean_hom_inner_product R m k).
Local Notation Leb := (@euclidean_lebesgue_measure R m).
Local Notation hLeb := (@euclidean_lebesgue_is_measure R m).
Variable U : set T.
Local Notation mu := (measure_restrict Leb U).
Local Notation hm := (measure_restrict_is_measure hLeb U).
Local Notation Meas F := (is_measure_measurable_function mu (partial_function_total (F : T -> HT))).
Local Notation I F b := (is_measure_integral mu (real_total_integrand F) b%:E).
Local Notation Sq F := (fun x : T => (N (F x))^+2).
Local Notation op := (@symmetric_operator_norm R H R^o N hN.1 (fun t : R^o => `|t|) 2).
Variable coeff : X -> A.
Hypotheses (hB : forall v w, is_borel_function (fun x : T => (elliptic_form_value (coeff x) v w : RT)))
  (hU : forall x, U x -> (op (coeff x) <= 2%:E)%E)
  (hCoercive : forall x, U x -> forall v, (N v)^+2/2 <= elliptic_form_value (coeff x) v v).
Local Notation pair F P := (fun x => elliptic_form_value (coeff x) (F x) (P x)).
Local Notation flux F := (fun x : X => @giusti_10_42_divergence_flux R m k (coeff x) (F x)).


Local Notation d W phi := (@current_map_differential R m k W phi).
Local Notation WE F phi := (fun x => elliptic_form_value (coeff x) (F x) (d U phi x)).
Local Notation E F P := (fun x : X => F x-P x).

Theorem menne_3_4_approximation_correction_energy (F P G : X -> H) b c :
  Meas P -> Meas G -> Meas (E F P) -> I (Sq G) b -> I (Sq (E F P)) c ->
  (forall phi, is_elliptic_system_test U phi -> I (WE F phi) 0) ->
  (forall phi, is_elliptic_system_test U phi ->
    exists v, I (WE G phi) v /\
      I (fun x => dot (-flux P x) (d U phi x)) v) ->
  (forall eps : R, 0 < eps -> exists phi s, is_elliptic_system_test U phi /\
    I (Sq (fun x => d setT phi x-G x)) s /\ s < eps^+2) ->
  Num.sqrt b <= 4*Num.sqrt c /\
  forall phi, is_elliptic_system_test U phi -> I (WE (fun x => P x+G x) phi) 0.
Proof.
move=> hP hG hE hb hc hEq hCorr hApprox.
have hBilin x := (elliptic_form_symmetric_bilinear (coeff x)).1.
have hPairs phi : is_elliptic_system_test U phi -> exists v,
    I (WE G phi) v /\ I (WE (E F P) phi) v /\ I (WE (fun x => P x+G x) phi) 0.
  move=> hPhi.
  have [v [hv hl]] := hCorr phi hPhi.
  have eL : (fun x => dot (-flux P x) (d U phi x)) = (fun x => -(WE P phi x)).
    by apply: funext=> x; rewrite (bilNl (inner_bilinear hH)) giusti_10_42_divergence_flux_pairing.
  rewrite eL in hl.
  have hNeg := @real_total_integral_scale R T mu hm _ _ (-1) hl.
  have eNeg : (fun x => (-1)*(-WE P phi x))=WE P phi.
    by apply: funext=> x; rewrite mulN1r opprK.
  rewrite eNeg mulN1r in hNeg.
  exists v; split; first exact hv.
  split.
  - have hSub := @real_total_integral_subtract R T mu hm _ _ _ _ (hEq phi hPhi) hNeg.
    have e : (fun x => WE F phi x-WE P phi x)=WE (E F P) phi.
      by apply: funext=> x; rewrite (bilBl (hBilin x)).
    by rewrite e sub0r opprK in hSub.
  have hSum := @real_total_integral_add R T mu hm _ _ _ _ hNeg hv.
  have e : (fun x => WE P phi x+WE G phi x)=WE (fun x => P x+G x) phi.
    by apply: funext=> x; rewrite (bilDl (hBilin x)).
  by rewrite e addNr in hSum.
split; last by move=> phi hPhi; have [v [_ [_ h]]] := hPairs phi hPhi.
apply: (@menne_3_4_dirichlet_correction_quadratic_stability R m k U coeff hB hU hCoercive
  G (E F P) b c hG hE hb hc).
move=> eps he.
have [phi [s [hPhi [hs hsE]]]] := hApprox eps he.
have [_ [_ [hD _]]] := @giusti_10_3_smooth_test_quadratic_moments R m k U phi hPhi.
have hBase := @hom_rank_one_baseP R X Y m k ex
  (@coordinate_basisP R m) ey (@coordinate_basisP R k).
have hSep := @finite_norm_metric_separable R H N hN _ _ hBase.
have hMinus := @giusti_10_1_measurable_scalar_product R T H dot hH mu hm hSep
  (fun _ => -1) (d setT phi) (@measurable_total_constant R T (real_norm_metric_space (@scalar_absolute_value_norm R)) mu hm (-1)) hD.
have hDiff := @giusti_10_1_measurable_field_sum R T H dot hH mu hm hSep
  G (fun x => (-1)*:d setT phi x) hG hMinus.
have eDiff : (fun x => G x+(-1)*:d setT phi x) = E G (d setT phi).
  by apply: funext=> x; rewrite scaleN1r.
rewrite eDiff in hDiff.
have eSq : Sq (fun x => d setT phi x-G x) = Sq (E G (d setT phi)).
  by apply: funext=> x; rewrite -[d setT phi x-G x]opprB (real_seminorm_negate hN.1).
rewrite eSq in hs.
have [v [hV [hVE _]]] := hPairs phi hPhi.
have hFull A0 w : I (WE A0 phi) w -> I (pair A0 (d setT phi)) w.
  move=> hW.
  apply: (@measure_integral_almost_equal R T mu hm _ _ _ hW).
  apply: (@measure_almost_everywhere_mono R T mu hm _ _ _
    (@measure_restrict_almost_everywhere_set R T Leb hLeb U))=> x hx.
  have e := (@elliptic_test_restricted_gradient R m k U phi hPhi).1 x hx.
  exists (pair A0 (d setT phi) x)%:E; by rewrite !real_total_integrand_graph e.
exists (d setT phi),s,v; split; first exact hDiff.
by split; [exact hs|split; [exact hsE|split; apply: hFull]].
Qed.
End InteriorApproximationEnergy.
