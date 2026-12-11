(** Giusti (2003), section 10.2, proof of (10.36)–(10.37).
    Split the original solution into the homogeneous field
    and the zero-trace comparison using the common signed load. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal topology ring.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct EuclideanHomInnerCharts
  EuclideanLebesgueDimensions FiniteCoordinates InnerMetric InnerNorm InnerProductUP
  HilbertFormCompactness RealNormUP NormDifferentialUP Hom CurrentMapDifferential
  EuclideanRankOneInner EllipticSystemForms EllipticTestExtension EllipticSymbolOperator SymmetricForms MeasureUP
  MeasureRestriction MeasureIntegralUP MeasureIntegralGraphEquivalence SummableRealFunctionUP
  PartialFunctionBasic MeasurableFunctionUP TotalScalarLpUP TotalScalarLpClosure LatticeL1ApproximationLaws
  RealPower EuclideanBallVolume TopologicalBorel TotalScalarCutoff Bilinear
  ExtendedRealOrderLimit EuclideanCoordinateMetric FieldCoordinateFunctional
  EllipticLegendreSufficiency MeasureIntegralUniqueness EllipticIntegrationByParts RadialHolderExtensionPolar
  SummableRealArithmetic HomCompositionDeterminant FiniteNormMetricPolish.
From Giusti2003 Require Import BoundaryHalfCube BoundaryHalfCubeCutoff BoundaryRoundPatchMeasure
  BoundaryZeroExtendedField BoundaryScalarProjectionMoment BoundaryChartZeroTraceTest.
From Giusti2003 Require Import BoundaryTangentialDerivativeIteration BoundarySquareRestriction.
From Giusti2003 Require Import BoundaryDirichletDivergenceComparison BoundaryMatchingTraceSubtraction
  BoundaryTraceDifferenceMoment.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section BoundaryGradientComparisonSplit.
Variables (R : realType) (n k : nat).
Local Notation m := (n.+1).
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
Local Notation Q := (@giusti_10_7_half_cube R n).
Local Notation Qi s := (@giusti_10_7_half_cube_interior R n s).
Local Notation cube s := (@giusti_10_20_full_cube R n s).
Local Notation half := [set x : E | 0 < @coordinate_head R n x].
Local Notation mu W := (measure_restrict Leb W).
Local Notation hm W := (measure_restrict_is_measure hLeb W).
Local Notation I W f a := (is_measure_integral (mu W) (real_total_integrand f) a%:E).
Local Notation M W T f := (is_measure_measurable_function (mu W) (partial_function_total (f : E -> T))).
Local Notation MY W f a := (M W YT f /\ I W (fun x => (NY (f x))^+2) a).
Local Notation MH W f a := (M W HT f /\ I W (fun x => (NH (f x))^+2) a).
Local Notation cut W := (@giusti_10_1_zero_field R E _ W).
Local Notation D f := (@current_map_differential R m k setT f).
Local Notation Lim z := (extended_order_limit (fun j => (z j)%:E) 0).
Local Notation rank := (@euclidean_rank_one_hom R m k).
Local Notation dotY := (@euclidean_inner_product R k).
Variables (A : S_m H R^o 2) (c : R).
Hypotheses (hc : 0 < c) (hRank : forall v w, c*(NX v)^+2*(NY w)^+2 <= elliptic_form_value A (rank v w) (rank v w)).
Local Notation a := (elliptic_form_value A).


Local Notation dotH := (@euclidean_hom_inner_product R m k).
Local Notation e := (@coordinate_basis R m).
Local Notation data f Q0 g phi := (fun x => dotH (f x-Q0) (D phi x)+dotY (g x) (phi x)).
Local Notation Trace u F := (@giusti_10_32_flat_trace R n k u F).
Local Notation mass r := (r*(2*r)^+n).
Local Notation coord f i j := (fun x => f x (e i) j).


Local Notation GH := (inner_norm_real_norm hH).
Variable eta : R.
Local Notation TD s u F := (@giusti_10_5_homogeneous_trace_data R n k A
  (fun j => cube (eta^+j*s)) 0%N u F).

Theorem giusti_10_36_half_cube_gradient_comparison_split :
  exists C : R, 0 <= C /\ forall r : R, 0 < r ->
  forall (u g : X -> Y) (F f : X -> H) (Q0 : H) b f0 g0,
    Trace u F -> MH (Q r) F b ->
    MH (Q r) (fun x => f x-Q0) f0 -> MY (Q r) g g0 ->
    (forall phi, is_elliptic_system_test (Q r) phi -> exists s : R,
      I half (fun x => a (F x) (D phi x)) s /\ I half (data f 0 g phi) s) ->
    exists (v z : X -> Y) (V Z : X -> H) pv pz,
      (forall x, u x=v x+z x) /\ (forall x, F x=V x+Z x) /\
      TD r v V /\ MH (Q r) V pv /\ MH (Q r) Z pz /\
      pz <= C*(f0+r^+2*g0) /\ pv <= 2*(b+pz).
Proof.
have [C [hC hComp]] := @giusti_10_33_half_cube_divergence_comparison R n k A c hc hRank.
exists C; split=> // r hr u g F f Q0 b f0 g0 hTrace hF hf hg hEq.
have [z [Z [pz [hZ [hZ0 [hCap hZE]]]]]] := @hComp r hr f g Q0 f0 g0 hf hg.
have eQ : half `&` cube (eta^+0*r)=Q r.
  by rewrite expr0 mul1r (@giusti_10_20_full_cube_half R n r hr).
have hMatch phi : is_elliptic_system_test (half `&` cube (eta^+0*r)) phi ->
    exists s : R, I half (fun x => a (F x) (D phi x)) s /\ I half (fun x => a (Z x) (D phi x)) s.
  rewrite eQ=> hPhi.
  have [s [hs hData]] := hEq phi hPhi.
  have [s0 [hs0 hData0]] := hZE phi hPhi.
  have e0 := EFin_inj (measure_integral_unique hData hData0).
  exists s; split; first exact: hs.
  by rewrite e0.
pose v x := u x-z x.
pose V x := F x-Z x.
have hTD := @giusti_10_32_matching_trace_subtraction R n k A (fun j => cube (eta^+j*r)) 0%N
  u z F Z hMatch hTrace hZ.
have hUR : Q r `<=` half by rewrite -eQ=> x [hx _].
have hUM := (@giusti_10_7_half_cube_volume R n r hr).1.
have [hZ1 [bz [hbz hBz]]] := @giusti_10_3_square_moment_restrict R E H _ hH Leb hLeb
  half (Q r) hUR hUM Z pz hZ0.1 hZ0.2.
have hBasis := @hom_rank_one_baseP R X Y m k e (@coordinate_basisP R m)
  (@coordinate_basis R k) (@coordinate_basisP R k).
have hSep := @finite_norm_metric_separable R H NH GH _ _ hBasis.
have [bv [hBv hVcap]] := @giusti_10_25_field_difference_moment R E H _ hH (mu (Q r)) (hm (Q r))
  hSep F Z b bz hF (conj hZ1 hbz).
exists v,z,V,Z,bv,bz.
split; first by move=> x; rewrite /v subrK.
split; first by move=> x; rewrite /V subrK.
split; first exact: hTD.
split; first exact: hBv.
split; first exact: (conj hZ1 hbz).
split; first exact: le_trans hBz hCap.
exact: le_trans (ler_norm _) hVcap.
Qed.
End BoundaryGradientComparisonSplit.
