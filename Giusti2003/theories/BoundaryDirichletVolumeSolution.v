(** Giusti (2003), Propositions 10.2–10.3, pp. 358–359.
    Construct the zero-trace comparison on the half-cube for a
    volume load and represent its approximants on the upper
    half-space. The signed volume integral uses the convention
    of the weak equation in Proposition 10.2. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal topology ring.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct EuclideanHomInnerCharts
  EuclideanLebesgueDimensions FiniteCoordinates InnerMetric InnerNorm InnerProductUP
  HilbertFormCompactness RealNormUP NormDifferentialUP Hom CurrentMapDifferential
  EuclideanRankOneInner EllipticSystemForms EllipticSymbolOperator SymmetricForms MeasureUP
  MeasureRestriction MeasureIntegralUP MeasureIntegralGraphEquivalence SummableRealFunctionUP
  PartialFunctionBasic MeasurableFunctionUP TotalScalarLpUP TotalScalarLpClosure LatticeL1ApproximationLaws
  RealPower EuclideanBallVolume TopologicalBorel TotalScalarCutoff Bilinear
  ExtendedRealOrderLimit EuclideanCoordinateMetric FieldCoordinateFunctional
  EllipticLegendreSufficiency MeasureIntegralUniqueness.
From Giusti2003 Require Import BoundaryHalfCube BoundaryHalfCubeCutoff BoundaryRoundPatchMeasure
  BoundaryZeroExtendedField BoundaryScalarProjectionMoment BoundaryChartZeroTraceTest.
From Giusti2003 Require Import DirichletPhysicalConstantSolution BoundaryDirichletZeroExtension BoundaryHalfCubePoincareScale.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section BoundaryDirichletVolumeSolution.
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

Theorem giusti_10_33_half_cube_volume_solution :
  exists C : R, 0 <= C /\ forall r : R, 0 < r ->
  forall (g : X -> Y) g0, MY (Q r) g g0 ->
  exists (u : X -> Y) (F : X -> H) (theta : nat -> X -> Y) p b (a_j b_j : nat -> R),
    MY half u p /\ MH half F b /\ MY half (cut (Q r) g) g0 /\
    (forall phi, is_elliptic_system_test (Q r) phi -> exists s : R,
      I half (fun x => a (F x) (D phi x)) s /\ I half (fun x => dotY (cut (Q r) g x) (phi x)) s) /\
    b <= C*r^+2*g0 /\
    (forall j, is_elliptic_system_test half (theta j)) /\
    (forall j, MY half (fun x => theta j x-u x) (a_j j)) /\
    (forall j, MH half (fun x => D (theta j) x-F x) (b_j j)) /\ Lim a_j /\ Lim b_j.
Proof.
have [K [hK hK0]] := @giusti_10_33_half_cube_poincare_scale R n.
pose C := 2*(c^-1)^+2*K^+2.
exists C; split; first exact: mulr_ge0 (mulr_ge0 (ler0n R 2) (sqr_ge0 _)) (sqr_ge0 _).
move=> r hr g g0 hg.
have hStrong := @elliptic_legendre_hadamard_sufficiency R m k A c hc hRank.
have [hUM hVol] := @giusti_10_7_half_cube_volume R n r hr.
have hB := open_borel_set (@giusti_10_7_half_cube_open R n r).
pose mass := r*(2*r)^+n.
have hMass : 0 < mass := mulr_gt0 hr (exprn_gt0 n (mulr_gt0 (ltr0n R 2) hr)).
have hG j : total_scalar_lp (mu (Q r)) (2:R)%:E (fun x => g x j).
  pose p := @field_coordinate_functional R k j.
  have [d [_ [_ hP]]] := @giusti_10_3_scalar_projection_square R E Y dotY hY
    (mu (Q r)) (hm (Q r)) p (hom_linear p) (@euclidean_coordinate_norm_bound R k j) g g0 hg.1 hg.2.
  exact: hP.
have hF (ij : ('I_m * 'I_k)%type) : total_scalar_lp (mu (Q r)) (2:R)%:E
    (fun x => (0 : H) (@coordinate_basis R m ij.1) ij.2).
  have e : (fun _ : E => (0 : H) (@coordinate_basis R m ij.1) ij.2) = fun _ => (0 : R^o).
    by apply: funext=> x; rewrite hom_zeroE ffunE.
  rewrite e; exact: (@total_scalar_lp_zero R E (mu (Q r)) (hm (Q r)) (2:R)%:E ltac:(by rewrite lee_fin ler1n)).
have hs := @giusti_10_32_physical_constant_solution R m k (Q r) (Qi r) A c hc hStrong
  (fun _ => 0) g hF hG mass (ltn0Sn n) hMass hVol hB.
destruct hs as (u & F & theta & hu & hF0 & [p hp] & hGrad & hEq & [b [z [gz [hb [hz [hgz hCap]]]]]] &
  ht & [a_j [b_j [hAj [hBj [hLA hLB]]]]]).
have eQ := @giusti_10_20_full_cube_half R n r hr.
have hUH : Q r `<=` half by rewrite -eQ=> x [hx _].
have hHalf := @giusti_8_5_flat_half_space_interior R n.
have hgE := @giusti_10_32_zero_extension_value R m k (Q r) half hUH hUM _ _ hg.
exists (cut (Q r) u),(cut (Q r) F),theta,p,b,a_j,b_j; split.
- exact: (@giusti_10_32_zero_extension_value R m k (Q r) half hUH hUM u p (conj hu hp)).
split.
- exact: (@giusti_10_32_zero_extension_gradient R m k (Q r) half hUH hUM F b (conj hF0 hb)).
split; first exact: hgE.
split.
- move=> phi hPhi.
  have [s [hs hV]] := hEq phi hPhi.
  have hS0 := @giusti_10_32_zero_extension_signed_integral R m (Q r) half hUH hUM _ _ hs.
  have hV0 := @giusti_10_32_zero_extension_signed_integral R m (Q r) half hUH hUM _ _ hV.
  exists s; split.
  + apply: (measure_integral_graph_equivalent _ hS0)=> x w.
    rewrite !real_total_integrand_graph.
    case: (pselect (Q r x))=> hx; first by rewrite total_scalar_cutoff_on // giusti_10_1_zero_field_on.
    by rewrite total_scalar_cutoff_off // giusti_10_1_zero_field_off // (bil0l (elliptic_form_symmetric_bilinear A).1).
  apply: (measure_integral_graph_equivalent _ hV0)=> x w.
  rewrite !real_total_integrand_graph.
  case: (pselect (Q r x))=> hx.
  + by rewrite total_scalar_cutoff_on // (bil0l (inner_bilinear hH)) add0r giusti_10_1_zero_field_on.
  by rewrite total_scalar_cutoff_off // giusti_10_1_zero_field_off // (bil0l (inner_bilinear hY)).
split.
- have ez : is_measure_integral (mu (Q r)) (real_total_integrand (fun _ : E => (0:R))) z%:E.
    apply: (measure_integral_graph_equivalent _ hz)=> x w.
    by rewrite !real_total_integrand_graph inner_norm0 expr0n.
  have e0 := EFin_inj (measure_integral_unique ez (@real_total_zero_integral R E (mu (Q r)) (hm (Q r)))).
  have eg := EFin_inj (measure_integral_unique hgz hg.2).
  rewrite e0 eg add0r (hK0 r hr) exprMn in hCap.
  have e : 2*(c^-1)^+2*(K^+2*r^+2*g0)=C*r^+2*g0 by rewrite /C; ring.
  by rewrite -e.
split.
- move=> j; exact: (@giusti_10_32_test_in_larger_domain R m k (Q r) half hUH hHalf (theta j) (ht j)).
have hErr j := @giusti_10_32_extend_dirichlet_test_errors R m k (Q r) half hUH hUM
  (theta j) u F (a_j j) (b_j j) (ht j) (hAj j) (hBj j).
by split; [move=> j; exact (hErr j).1 | split; [move=> j; exact (hErr j).2 | split]].
Qed.
End BoundaryDirichletVolumeSolution.
