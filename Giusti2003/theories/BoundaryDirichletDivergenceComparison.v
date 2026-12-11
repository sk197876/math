(** Giusti (2003), Proposition 10.2, equations (10.32)–(10.33).
    Subtract the constant comparison from the divergence datum.
    The constant has zero integral against the compact test
    gradient. Solve the signed problem on the half-cube. *)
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
  SummableRealArithmetic.
From Giusti2003 Require Import BoundaryHalfCube BoundaryHalfCubeCutoff BoundaryRoundPatchMeasure
  BoundaryZeroExtendedField BoundaryScalarProjectionMoment BoundaryChartZeroTraceTest.
From Giusti2003 Require Import DirichletPhysicalConstantSolution BoundaryDirichletZeroExtension
  BoundaryHalfCubePoincareScale BoundaryMatchingTraceSubtraction BoundaryGradientCoordinateLtwo
  BoundaryAffineHomogeneousEquation.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section BoundaryDirichletDivergenceComparison.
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

Theorem giusti_10_33_half_cube_divergence_comparison :
  exists C : R, 0 <= C /\ forall r : R, 0 < r ->
  forall (f : X -> H) (g : X -> Y) (Q0 : H) f0 g0,
    MH (Q r) (fun x => f x-Q0) f0 -> MY (Q r) g g0 ->
  exists (u : X -> Y) (F : X -> H) b, Trace u F /\ MH half F b /\
    b <= C*(f0+r^+2*g0) /\
    forall phi, is_elliptic_system_test (Q r) phi -> exists s : R,
      I half (fun x => a (F x) (D phi x)) s /\ I half (data f 0 g phi) s.
Proof.
have [K [hK hK0]] := @giusti_10_33_half_cube_poincare_scale R n.
pose C0 := 2*(c^-1)^+2.
pose C := C0+C0*K^+2.
have hC0 : 0 <= C0 := mulr_ge0 (ler0n R 2) (sqr_ge0 _).
have hC : 0 <= C := addr_ge0 hC0 (mulr_ge0 hC0 (sqr_ge0 _)).
exists C; split; first exact: hC.
move=> r hr f g Q0 f0 g0 hf hg.
have hStrong := @elliptic_legendre_hadamard_sufficiency R m k A c hc hRank.
have [hUM hVol] := @giusti_10_7_half_cube_volume R n r hr.
have hB := open_borel_set (@giusti_10_7_half_cube_open R n r).
have hMass : 0 < mass r := mulr_gt0 hr (exprn_gt0 n (mulr_gt0 (ltr0n R 2) hr)).
pose f1 x := f x-Q0.
have hG j : total_scalar_lp (mu (Q r)) (2:R)%:E (fun x => g x j).
  pose p := @field_coordinate_functional R k j.
  have [d [_ [_ hP]]] := @giusti_10_3_scalar_projection_square R E Y dotY hY
    (mu (Q r)) (hm (Q r)) p (hom_linear p) (@euclidean_coordinate_norm_bound R k j) g g0 hg.1 hg.2.
  exact: hP.
have hF := @giusti_10_26_gradient_coordinate_ltwo R m k E (mu (Q r)) (hm (Q r)) f1 f0 hf.1 hf.2.
have hs := @giusti_10_32_physical_constant_solution R m k (Q r) (Qi r) A c hc hStrong
  f1 g (fun ij => hF ij.1 ij.2) hG (mass r) (ltn0Sn n) hMass hVol hB.
destruct hs as (u & F & theta & hu & hF0 & [p hp] & hGrad & hEq &
  [b [bf [bg [hb [hbf [hbg hCap]]]]]] & hT & [a_j [b_j [hAj [hBj [hLA hLB]]]]]).
have eQ := @giusti_10_20_full_cube_half R n r hr.
have hUH : Q r `<=` half by rewrite -eQ=> x [hx _].
have hHalf := @giusti_8_5_flat_half_space_interior R n.
have hU0 := @giusti_10_32_zero_extension_value R m k (Q r) half hUH hUM u p (conj hu hp).
have hD0 := @giusti_10_32_zero_extension_gradient R m k (Q r) half hUH hUM F b (conj hF0 hb).
have hTest j := @giusti_10_32_test_in_larger_domain R m k (Q r) half hUH hHalf (theta j) (hT j).
have hErr j := @giusti_10_32_extend_dirichlet_test_errors R m k (Q r) half hUH hUM
  (theta j) u F (a_j j) (b_j j) (hT j) (hAj j) (hBj j).
exists (cut (Q r) u),(cut (Q r) F),b; split.
- exists theta,p,b,a_j,b_j.
  exact: (conj hU0 (conj hD0 (conj hTest (conj (fun j => (hErr j).1) (conj (fun j => (hErr j).2) (conj hLA hLB)))))).
split; first exact: hD0.
split.
- have ef := EFin_inj (measure_integral_unique hbf hf.2).
  have eg := EFin_inj (measure_integral_unique hbg hg.2).
  rewrite ef eg (hK0 r hr) exprMn in hCap.
  apply: le_trans hCap _.
  have hf0 : 0 <= f0.
    have h := @total_integral_nonnegative R E (mu (Q r)) _ _ (hm (Q r)) (fun x => sqr_ge0 (NH (f1 x))) hf.2.
    by move: h; rewrite lee_fin.
  have hg0 : 0 <= g0.
    have h := @total_integral_nonnegative R E (mu (Q r)) _ _ (hm (Q r)) (fun x => sqr_ge0 (NY (g x))) hg.2.
    by move: h; rewrite lee_fin.
  rewrite -subr_ge0.
  have e : C*(f0+r^+2*g0)-C0*(f0+K^+2*r^+2*g0) = C0*K^+2*f0+C0*r^+2*g0.
    by rewrite /C; ring.
  rewrite e; exact: addr_ge0 (mulr_ge0 (mulr_ge0 hC0 (sqr_ge0 _)) hf0)
    (mulr_ge0 (mulr_ge0 hC0 (sqr_ge0 _)) hg0).
move=> phi hPhi.
have [s [hs hData]] := hEq phi hPhi.
have hS := @giusti_10_32_zero_extension_signed_integral R m (Q r) half hUH hUM _ _ hs.
have hM := @giusti_10_32_zero_extension_signed_integral R m (Q r) half hUH hUM _ _ hData.
exists s; split.
- apply: (measure_integral_graph_equivalent _ hS)=> x w.
  rewrite !real_total_integrand_graph.
  case: (pselect (Q r x))=> hx; first by rewrite total_scalar_cutoff_on // giusti_10_1_zero_field_on.
  by rewrite total_scalar_cutoff_off // giusti_10_1_zero_field_off // (bil0l (elliptic_form_symmetric_bilinear A).1).
have hAll : I half (data f Q0 g phi) s.
  apply: (measure_integral_graph_equivalent _ hM)=> x w.
  rewrite !real_total_integrand_graph.
  case: (pselect (Q r x))=> hx; first by rewrite total_scalar_cutoff_on.
  have hD := (@elliptic_test_restricted_gradient R m k (Q r) phi hPhi).2 x hx.
  have [P [_ [hPQ hOff]]] := hPhi.2.
  have hP0 := hOff x (fun h => hx (@hPQ x h)).
  by rewrite total_scalar_cutoff_off // hD hP0 (bil0r (inner_bilinear hH)) (bil0r (inner_bilinear hY)) add0r.
have hPhi0 := @giusti_10_32_test_in_larger_domain R m k (Q r) half hUH hHalf phi hPhi.
have hConstant := @giusti_10_25_constant_differential_equation R n k (@laplace_form R m k) Q0 phi hPhi0.
have hConstant0 : I half (fun x => dotH Q0 (D phi x)) 0%R.
  apply: (measure_integral_graph_equivalent _ hConstant)=> x w.
  by rewrite !real_total_integrand_graph /laplace_form /elliptic_form_value two_form_of_bilinearE.
have hData0 := @real_total_integral_add R E (mu half) (hm half) _ _ _ _ hAll hConstant0.
rewrite addr0 in hData0.
apply: (measure_integral_graph_equivalent _ hData0)=> x w.
by rewrite !real_total_integrand_graph subr0 (bilBl (inner_bilinear hH)) addrAC subrK.
Qed.
End BoundaryDirichletDivergenceComparison.
