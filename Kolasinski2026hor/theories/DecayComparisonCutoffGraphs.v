(** MK2, Lemma 9.13. Pass from the comparison solution and
    the scaled cutoff of the standing data to the actual
    comparison graph and its reach, curvature and nearest points. *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets
  functions reals constructive_ereal ereal lra.
From Federer Require Import TensorUP Hom GrassmannAbbreviations EuclideanInnerProduct
  InnerMetric InnerNorm InnerNormInequalities HilbertFormCompactness RealNormUP
  NormRegularity NormDifferentialUP EuclideanHomOperator EuclideanHomInnerCharts
  OrthogonalMaps EuclideanRectangularAdjoint CurrentMapDifferential
  EllipticSystemForms EuclideanLebesgueDimensions MeasureUP MeasureIntegralUP SummableRealFunctionUP.
From Federer1959 Require Import ReachDefinition NearestPointDisplacements NearestPointContinuity.
From Allard Require Import AllardGrassmann AllardFiniteMeanCurvature.
From MK2 Require Import AreaIntegrand HeightCurvatureBound HeightCylinderGeometry
  DecayComparisonCutoff DecayComparisonDifferentialBounds DecayComparisonGraphs.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section DecayComparisonCutoffGraphs.
Variables (R : realType) (k l : nat).
Local Notation n := (k+l)%N.
Local Notation E d := (R_n R d).
Local Notation P d := (@euclidean_inner_product R d).
Local Notation IP d := (@euclidean_inner_productP R d).
Local Notation X d := (inner_metric_space (IP d)).
Local Notation N d := (inner_norm (IP d)).
Local Notation hN d := (inner_norm_real_norm (IP d)).
Local Notation abs := (fun t : R^o => `|t|).
Local Notation hAbs := (@scalar_absolute_value_norm R).
Local Notation adj := euclidean_rectangular_adjoint.
Local Notation diff := (@current_map_differential R k l).
Local Notation Phi := (@mk2_7_2_area_integrand R k l).
Local Notation HH := (Hom (E k) (E l)).
Local Notation NH := (inner_norm (@euclidean_hom_inner_productP R k l)).
Variables (p : Hom (E n) (E k)) (q : Hom (E n) (E l)).
Local Notation j := (adj p).
Local Notation i := (adj q).
Variables (T : projection_grassmann R n k) (s cp c1 c2 Lambda : R).
Variables (u : E k -> E l) (chi : E k -> R^o).
Local Notation A := [set x : E k | N k x < 32*s].
Local Notation B := [set x : E k | N k x < 8*s].
Local Notation C := [set x : E k | N k x < 4*s].
Local Notation K := [set x : E k | N k x <= (7/4)*s].
Local Notation cstar := ((1+c1+c2)*(3+cp)).
Local Notation f := (@mk2_9_11_comparison_cutoff R k l s chi u).
Local Notation w := (fun x : X k => j x+i (f x)).
Local Notation M := (w @` setT).
Local Notation cyl := (@mk2_closed_cylinder R n k T (0:X n) s s).

Theorem mk2_9_13_comparison_cutoff_graphs
    (Dchi : E k -> Hom (E k) R^o) (D2chi : E k -> E k -> Hom (E k) R^o)
    (Du : E k -> HH) (D2u : E k -> E k -> HH) (Dphi : HH -> Hom HH R^o) :
  0 < s -> 0 <= cp -> 0 <= c1 -> 0 <= c2 -> 0 <= Lambda -> cstar*Lambda <= 1/16 ->
  is_orthogonal_map (P k) (P n) (hom_as_linear j) ->
  is_orthogonal_map (P l) (P n) (hom_as_linear i) ->
  (forall x y, P n (j x) (i y) = 0) ->
  (forall z, z = j (p z)+i (q z)) ->
  cancel j p -> cancel i q -> (forall y, p (i y) = 0) ->
  (set_val T : Hom (E n) (E n)) = hom_comp j p ->
  norm_class_all_orders (hN k) hAbs setT chi ->
  norm_class_all_orders (hN k) (hN l) A u ->
  (forall x, N k x <= 3/2 -> chi x = 1) ->
  (forall x, 7/4 < N k x -> chi x = 0) ->
  (forall x, 0 <= chi x <= 1) ->
  (forall x, C x -> has_norm_differential (N k) abs C (fun y => chi (s^-1 *: y)) x (Dchi x)) ->
  (forall x a, C x -> has_norm_differential (N k) abs C (fun y => Dchi y a) x (D2chi x a)) ->
  (forall x a, C x -> `|Dchi x a| <= (c1/s)*N k a) ->
  (forall x a b, C x -> `|D2chi x a b| <= (c2/s^+2)*(N k a*N k b)) ->
  (forall x, C x -> has_norm_differential (N k) (N l) C u x (Du x)) ->
  (forall x a, C x -> has_norm_differential (N k) (N l) C (fun y => Du y a) x (D2u x a)) ->
  (forall x, C x -> N l (u x) <= cp*Lambda*s) ->
  (forall x a, C x -> N l (Du x a) <= Lambda*N k a) ->
  (forall x a b, N k x <= 2*s -> N l (D2u x a b) <= (Lambda/(32*s))*(N k a*N k b)) ->
  (forall H, has_norm_differential NH abs setT Phi H (Dphi H)) ->
  (forall theta, is_elliptic_system_test B theta ->
    is_measure_integral (@euclidean_lebesgue_measure R k)
      (real_total_integrand (fun x => Dphi (diff A u x) (diff setT theta x))) 0%E) ->
  exists (Df : E k -> HH) (D2f : E k -> Hom (E k) HH),
    (forall x, has_norm_differential (N k) (N l) setT f x (Df x)) /\
    (forall x, has_norm_differential (N k) (@euclidean_operator_norm R k l) setT Df x (D2f x)) /\
    (forall x, N l (f x) <= s/16) /\
    (forall x a, N l (Df x a) <= (cstar*Lambda)*N k a) /\
    (forall x a b, N l (D2f x a b) <= (cstar*Lambda/s)*(N k a*N k b)) /\
    ((16*s)%:E <= federer1959_reach M)%E /\
    (@mk2_height_curvature_bound R n k M <= ((16*s)^-1)%:E)%E /\
    (forall z, M z -> N k (p z) < 3*s/2 -> @allard_is_finite_mean_curvature R n k M z 0) /\
    forall z, cyl z ->
      [ /\ federer1959_unp M z,
        (federer1959_distance M z <= (17*s/16)%:E)%E &
        N k (p (federer1959_nearest_point M z)) < 3*s/2 ].
Proof.
move=> s0 cp0 c10 c20 Lambda0 small is_j is_i orth split_coord pp qq pq plane
  smooth_chi smooth_u plateau outside range diff_chi diff_Dchi first_chi second_chi
  diff_u diff_Du height first_u second_u diff_Phi equation.
have [smooth_f agrees [vanishes _]] :=
  @mk2_9_11_comparison_cutoff_properties R k l s chi u s0 smooth_chi smooth_u plateau outside.
have inside x : K x -> N k x <= 2*s.
  move=> Kx; change (is_true (N k x <= (7/4)*s)) in Kx; lra.
have [Df [D2f [diff_f diff_Df height_f first_f second_f]]] :=
  @mk2_9_13_comparison_differential_bounds R k l s cp c1 c2 Lambda chi u Dchi Du D2chi D2u
    s0 cp0 c10 c20 Lambda0 small (smooth_f 2%N) vanishes (fun x _ => range (s^-1 *: x))
    diff_chi diff_u diff_Dchi diff_Du height first_chi second_chi first_u
    (fun x a b Kx => second_u x a b (inside x Kx)).
have [height_bound [slope_bound [curvature_bound [reach [curvature [minimal nearest]]]]]] :=
  @mk2_9_13_comparison_graphs_from_solution R k l p q T s u f Df D2f Dphi cstar Lambda
    s0 is_j is_i orth split_coord pp qq pq plane smooth_u smooth_f agrees diff_f diff_Df
    small height_f first_f second_f diff_Phi equation.
exists Df, D2f.
exact (conj diff_f (conj diff_Df (conj height_bound (conj slope_bound
  (conj curvature_bound (conj reach (conj curvature (conj minimal nearest)))))))).
Qed.

End DecayComparisonCutoffGraphs.
