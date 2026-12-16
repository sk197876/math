(** MK2, Lemma 6.11, p. 19. Apply Morrey to the value and
    weak gradient of the solved adjoint, then use zero extension
    and contraction to obtain the bounded-gradient test sequence. *)
From mathcomp Require Import all_boot all_order all_algebra finmap
  boolp functions classical_sets reals constructive_ereal ereal topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct EuclideanHomInnerCharts
  EuclideanLebesgueDimensions InnerMetric InnerNorm InnerNormedTopology InnerProductUP
  HilbertFormCompactness RealNormUP NormMetric NormMetricScaleContinuity RealMetricBackground BorelFunctionBasic MeasurableTotalBasic EllipticL2
  EuclideanBallVolume EllipticLocalMeasurability Hom FiniteCoordinates NormDifferentialUP CurrentMapDifferential
  EllipticSystemForms MeasureUP MeasureRestriction MeasureAlmostUP MeasureAlmostBasic
  MeasurableFunctionUP PartialFunctionBasic MeasureIntegralUP SummableRealFunctionUP
  TotalScalarLpUP TotalScalarLpFiniteSeminorm ExtendedRealOrderLimit.
From GT2001 Require Import SobolevGradientLength PotentialMorreyMollification.
From Giusti2003 Require Import DirichletEuclideanMeasurability BoundaryZeroExtendedField.
From MK2 Require Import DirichletSobolevSpace DirichletSobolevJets DirichletGradientLength
  DirichletQuadraticApproximation DirichletVectorTraceTests DirichletAdjointMorrey
  DirichletAdjointExtension DirichletAdjointTests.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section DirichletAdjointRegularity.
Variables (R : realType) (m k : nat) (p : R).
Hypotheses (hDim : (0 < m)%N) (hp : 2 <= p) (hpDim : m%:R < p).
Local Notation X := (R_n R m).
Local Notation Y := (R_n R k).
Local Notation H := (Hom X Y).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation hY := (@euclidean_inner_productP R k).
Local Notation hH := (@euclidean_hom_inner_productP R m k).
Local Notation NX := (inner_norm hX).
Local Notation NY := (inner_norm hY).
Local Notation NH := (inner_norm hH).
Local Notation E := (inner_metric_space hX).
Local Notation YT := (inner_metric_space hY).
Local Notation HT := (inner_metric_space hH).
Local Notation Leb := (@euclidean_lebesgue_measure R m).
Local Notation hLeb := (@euclidean_lebesgue_is_measure R m).
Local Notation e := (@coordinate_basis R m).
Local Notation U := [set x : E | NX (x-(0:E)) < 1].
Local Notation hU := (@gt_ball_norm_domain_interior R m (0:E) 1).
Local Notation mu := (measure_restrict Leb U).
Local Notation hm := (measure_restrict_is_measure hLeb U).
Local Notation Meas T f := (is_measure_measurable_function mu (partial_function_total (f : E -> T))).
Local Notation I g a := (is_measure_integral mu (real_total_integrand g) a%:E).
Local Notation u := (@mk2_6_11_sobolev_value R m k).
Local Notation F := (@mk2_6_11_sobolev_gradient R m k).
Local Notation J1 := [the finType of ('I_m * 'I_k)%type].
Local Notation J := [the finType of ('I_k + (('I_m * 'I_k) + ('I_m * 'I_m * 'I_k)))%type].
Local Notation V := (GRing.Lmodule.clone R (J -> X -> R^o) _).
Local Notation N f := (finite_total_scalar_lp_norm mu p%:E f).
Local Notation D phi := (@current_map_differential R m k U phi).
Local Notation Lim seq a := (extended_order_limit (fun i => (seq i)%:E) a%:E).

Theorem mk2_6_11_adjoint_regularized_tests :
  exists C, 0 <= C /\ forall (v : V) K,
  @mk2_6_11_sobolev_coordinates R m k U hU p v ->
  0 <= K -> \sum_(j : J) N (v j) <= K ->
  let M := C*K in
  is_measure_measurable_function mu (partial_function_total (F v : E -> HT)) /\
  measure_almost_everywhere mu [set x | NH (F v x) <= M] /\
  exists (phi : nat -> X -> Y) (B : nat -> R),
    (forall n, is_elliptic_system_test U (phi n)) /\
    (forall n, 0 <= B n <= M+1) /\ Lim B M /\
    (forall n x, U x -> NH (D (phi n) x) <= B n) /\
    measure_almost_everywhere mu [set x | Lim (fun n => NH (D (phi n) x-F v x)) 0].
Proof.
have [C [hC hBound]] := @mk2_6_11_adjoint_value_and_gradient_bounded R m k p hDim hpDim.
have hEqU : U=[set x : E | `|x|<1].
  by apply/seteqP; split=> x; rewrite /= subr0 inner_norm_topologyE.
have hUM := @gt_ball_lebesgue_measurable R m (0:E) 1.
have [hUMass hMass] := @euclidean_unit_ball_volumeE R m.
pose mass := @euclidean_unit_ball_volume R m.
have hVol : mu setT=mass%:E by rewrite /measure_restrict setIT hEqU.
have hp1 : 1 < p := lt_le_trans (ltr1n R 2) hp.
exists C; split=> // v K hv hK hNK M.
have hM : 0 <= M := mulr_ge0 hC hK.
have [hV [hF _]] := @mk2_6_11_sobolev_jet_properties R m k U hU p v hv.
have hu1 := @giusti_10_61_euclidean_value_measurable R E k mu hm (u v) (fun j => (hV j).1.2.1).
have hF1 := @giusti_10_61_euclidean_gradient_measurable R E m k mu hm (F v) (fun q : J1 => (hF q.1 q.2).1.2.1).
have hUlen := @gt_sobolev_gradient_length_lp R E k mu hm p (ltW hp1) (u v) (fun j => (hV j).1).
have hFlen := (@mk2_6_11_hilbert_gradient_norm_from_coordinates R m k mu hm p (ltW hp1) (F v)
  (fun q : J1 => (hF q.1 q.2).1)).1.
have [Q [_ hQ]] := @mk2_6_11_quadratic_moment_bound R E mu hm p mass hp (ltW hMass) hVol.
have [a [ha _]] := @hQ _ hUlen (fun x => inner_norm_nonnegative hY _).
have [b [hb _]] := @hQ _ hFlen (fun x => inner_norm_nonnegative hH _).
have [theta [aE [bE [hTest [haE [hbE [haL hbL]]]]]]] := @mk2_6_11_quadratic_compact_tests_of_trace
  R m k U hU hUM p mass hp (ltW hMass) hVol (u v) (F v) hV hF.
have hAF : measure_almost_everywhere mu [set x | NY (u v x) <= M /\ NH (F v x) <= M].
  apply: (@measure_almost_everywhere_mono R E mu hm _ _ _ (hBound v hv))=> x [huX hFX].
  have hNM := @ler_wpM2l R C hC _ _ hNK.
  by split; [exact: le_trans huX hNM|exact: le_trans hFX hNM].
split; first exact: hF1.
split.
- apply: (@measure_almost_everywhere_mono R E mu hm _ _ _ hAF)=> x hx.
  exact: hx.2.
have [hV2 [hF2 [[a0 ha0] [[b0 hb0] [hWeak hAE]]]]] := @mk2_6_11_adjoint_zero_extension
  R m k U hUM mass (ltW hMass) hVol (u v) (F v) a b M M theta aE bE hu1 ha hF1 hb hM hM hAF
  hTest haE hbE haL hbL.
have hV3 := @elliptic_inner_norm_measurable R E Leb Y _ hY _ hLeb hV2.
have hF3 := @elliptic_inner_norm_measurable R E Leb H _ hH _ hLeb hF2.
have hF4 : measure_almost_everywhere Leb [set x | NH (giusti_10_1_zero_field U (F v) x) <= M].
  apply: (@measure_almost_everywhere_mono R E Leb hLeb _ _ _ hAE)=> x hx.
  exact: hx.2.
exact: (@mk2_6_11_bounded_adjoint_test_sequence R m k (u v) (F v) a0 b0 M hM hV3 hF3 ha0 hb0 hWeak hF4).
Qed.
End DirichletAdjointRegularity.
