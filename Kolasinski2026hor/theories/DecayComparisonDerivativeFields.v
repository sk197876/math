(** MK2, proof of Lemma 9.13. Supply the derivative fields
    in the product rule from the smooth comparison solution
    and from the scaled cutoff with its original first and
    second derivative bounds. *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets
  functions reals constructive_ereal ereal lra.
From Federer Require Import TensorUP Hom GrassmannAbbreviations EuclideanInnerProduct
  InnerMetric InnerNorm HilbertFormCompactness RealNormUP FiniteCoordinates
  NormRegularity NormDifferentialUP NormDifferentialLocal NormOpenDomainLaws
  HomSpaceTopology EuclideanHomOperator CurrentMapDifferential
  ContinuousMultilinearUP ContinuousMultilinearSealed ContinuousMultilinearOne
  NormHigherDifferentialUP RegularityStatement RegularityJetPartials OrthogonalMaps
  EuclideanRectangularAdjoint EuclideanHomInnerCharts EllipticSystemForms EuclideanLebesgueDimensions
  MeasureUP MeasureIntegralUP SummableRealFunctionUP.
From Federer1959 Require Import ReachDefinition NearestPointDisplacements NearestPointContinuity.
From Allard Require Import AllardGrassmann AllardFiniteMeanCurvature.
From MK2 Require Import AreaIntegrand HeightCurvatureBound HeightCylinderGeometry
  DecayComparisonCutoff DecayComparisonBilinearJet DecayComparisonCutoffGraphs.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section DecayComparisonDerivativeFields.
Variables (R : realType) (k l : nat).
Local Notation E d := (R_n R d).
Local Notation IP d := (@euclidean_inner_productP R d).
Local Notation N d := (inner_norm (IP d)).
Local Notation hN d := (inner_norm_real_norm (IP d)).
Local Notation X := (E k).
Local Notation Y := (E l).
Local Notation abs := (fun z : R^o => `|z|).
Local Notation hAbs := (@scalar_absolute_value_norm R).
Local Notation Z j := (@ContinuousMultilinear.space R j X R^o (N k) abs (hN k) hAbs).
Local Notation ev j := (@ContinuousMultilinear.evaluation R j X R^o (N k) abs (hN k) hAbs).
Local Notation ZN j := (@ContinuousMultilinear.norm R j X R^o (N k) abs (hN k) hAbs).
Local Notation laws j := (@ContinuousMultilinear.laws R j X R^o (N k) abs (hN k) hAbs).
Local Notation UZ j := (@ContinuousMultilinear.space R j X Y (N k) (N l) (hN k) (hN l)).
Local Notation UZN j := (@ContinuousMultilinear.norm R j X Y (N k) (N l) (hN k) (hN l)).
Local Notation Ulaws j := (@ContinuousMultilinear.laws R j X Y (N k) (N l) (hN k) (hN l)).
Variables (s c1 c2 Lambda : R) (u : X -> Y) (chi : X -> R^o).
Local Notation A := [set x : X | N k x < 32*s].
Local Notation C := [set x : X | N k x < 4*s].
Local Notation UJ j := (@regularity_jet R k Y _ (IP l) A u j).
Local Notation diff_u := (@current_map_differential R k l A u).
Local Notation scaled := (fun x : X => chi (s^-1 *: x)).

Theorem mk2_9_13_comparison_derivative_fields (F : X -> Z 1%N) (G : X -> Z 2%N) :
  0 < s -> norm_class_all_orders (hN k) (hN l) A u ->
  (forall x, has_norm_higher_differential (N k) (fun j => ev j) (fun j => ZN j) setT chi 1%N x (F x)) ->
  (forall x, has_norm_higher_differential (N k) (fun j => ev j) (fun j => ZN j) setT chi 2%N x (G x)) ->
  (forall x, ZN 1%N (F x) <= c1) -> (forall x, ZN 2%N (G x) <= c2) ->
  (forall x, C x -> euclidean_operator_norm (diff_u x) <= Lambda) ->
  (forall x, N k x <= 2*s -> UZN 2%N (UJ 2%N x) <= Lambda/(32*s)) ->
  exists (Dchi : X -> Hom X R^o) (D2chi : X -> X -> Hom X R^o)
    (Du : X -> Hom X Y) (D2u : X -> X -> Hom X Y),
    (forall x, C x -> has_norm_differential (N k) abs C scaled x (Dchi x)) /\
    (forall x a, C x -> has_norm_differential (N k) abs C (fun y => Dchi y a) x (D2chi x a)) /\
    (forall x a, C x -> `|Dchi x a| <= (c1/s)*N k a) /\
    (forall x a b, C x -> `|D2chi x a b| <= (c2/s^+2)*(N k a*N k b)) /\
    (forall x, C x -> has_norm_differential (N k) (N l) C u x (Du x)) /\
    (forall x a, C x -> has_norm_differential (N k) (N l) C (fun y => Du y a) x (D2u x a)) /\
    (forall x a, C x -> N l (Du x a) <= Lambda*N k a) /\
    forall x a b, N k x <= 2*s -> N l (D2u x a b) <= (Lambda/(32*s))*(N k a*N k b).
Proof.
move=> s0 smooth chi_first chi_second bound_first bound_second u_first u_second.
have [F_s [actual_F bound_F]] := @mk2_9_13_scaled_cutoff_differential R k s chi 1%N F c1 s0 chi_first bound_first.
have [G_s [actual_G bound_G]] := @mk2_9_13_scaled_cutoff_differential R k s chi 2%N G c2 s0 chi_second bound_second.
have [D2chi [dc [d2c [first_c second_c]]]] := @mk2_9_13_comparison_jet_slots R X R^o (N k) abs
  (hN k) hAbs setT scaled F_s G_s (fun x _ => actual_F x) (fun x _ => actual_G x).
pose Dchi x := continuous_multilinear_one_operator (laws 1%N) (F_s x).
have [D2u [du [d2u [first_u second_u]]]] := @mk2_9_13_comparison_jet_slots R X Y (N k) (N l)
  (hN k) (hN l) A u (UJ 1%N) (UJ 2%N)
  (fun x Ax => @regularity_jet_actual R k Y _ (IP l) A u 1%N x (smooth 1%N) Ax)
  (fun x Ax => @regularity_jet_actual R k Y _ (IP l) A u 2%N x (smooth 2%N) Ax).
pose Du x := continuous_multilinear_one_operator (Ulaws 1%N) (UJ 1%N x).
have C_A : C `<=` A.
  move=> x Cx; change (is_true (N k x < 4*s)) in Cx; change (is_true (N k x < 32*s)); lra.
have interior_C x : C x -> norm_domain_interior (N k) C x.
  move=> Cx.
  have radius : N k (x-0) < 4*s by rewrite subr0.
  have local := @norm_open_ball_domain_interior R X (N k) (hN k) 0 (4*s) x radius.
  have equal : (fun y : X => is_true (N k (y-0) < 4*s)) = C.
    by apply: funext=> y; rewrite subr0.
  by rewrite equal in local.
exists Dchi, D2chi, Du, D2u.
split.
- move=> x Cx.
  exact: (@norm_differential_restrict R X R^o (N k) abs setT C scaled x (Dchi x)
    (fun _ _ => Logic.I) (interior_C x Cx) (dc x Logic.I)).
split.
- move=> x a Cx.
  exact: (@norm_differential_restrict R X R^o (N k) abs setT C (fun y => Dchi y a) x (D2chi x a)
    (fun _ _ => Logic.I) (interior_C x Cx) (d2c x a Logic.I)).
split.
- move=> x a _; rewrite expr1 in bound_F.
  exact: le_trans (first_c x a) (@ler_wpM2r R (N k a) (inner_norm_nonnegative (IP k) a) _ _ (bound_F x)).
split.
- move=> x a b _; apply: le_trans (second_c x a b Logic.I) _.
  exact (@ler_wpM2r R (N k a*N k b)
    (mulr_ge0 (inner_norm_nonnegative (IP k) a) (inner_norm_nonnegative (IP k) b)) _ _ (bound_G x)).
split.
- move=> x Cx.
  exact: (@norm_differential_restrict R X Y (N k) (N l) A C u x (Du x)
    C_A (interior_C x Cx) (du x (C_A x Cx))).
split.
- move=> x a Cx.
  exact: (@norm_differential_restrict R X Y (N k) (N l) A C (fun y => Du y a) x (D2u x a)
    C_A (interior_C x Cx) (d2u x a (C_A x Cx))).
split.
- move=> x a Cx.
  have same := @current_map_differential_unique R k l A u x (Du x) (du x (C_A x Cx)).
  rewrite -same.
  apply: le_trans (hom_operator_norm_bound (IP k) (IP l) (@coordinate_basisP R k) (diff_u x) a) _.
  exact (@ler_wpM2r R (N k a) (inner_norm_nonnegative (IP k) a) _ _ (u_first x Cx)).
- move=> x a b near.
  have Ax : A x by change (is_true (N k x < 32*s)); lra.
  apply: le_trans (second_u x a b Ax) _.
  exact (@ler_wpM2r R (N k a*N k b)
    (mulr_ge0 (inner_norm_nonnegative (IP k) a) (inner_norm_nonnegative (IP k) b)) _ _ (u_second x near)).
Qed.

Local Notation n := (k+l)%N.
Local Notation Xn := (inner_metric_space (IP n)).
Local Notation Xk := (inner_metric_space (IP k)).
Local Notation P d := (@euclidean_inner_product R d).
Local Notation B := [set x : X | N k x < 8*s].
Local Notation HH := (Hom X Y).
Local Notation NH := (inner_norm (@euclidean_hom_inner_productP R k l)).
Local Notation Phi := (@mk2_7_2_area_integrand R k l).
Variables (p : Hom (E n) X) (q : Hom (E n) Y) (T : projection_grassmann R n k) (cp : R).
Local Notation j := (euclidean_rectangular_adjoint p).
Local Notation i := (euclidean_rectangular_adjoint q).
Local Notation cstar := ((1+c1+c2)*(3+cp)).
Local Notation v := (@mk2_9_11_comparison_cutoff R k l s chi u).
Local Notation M := ((fun x : Xk => j x+i (v x)) @` setT).
Local Notation cyl := (@mk2_closed_cylinder R n k T (0:Xn) s s).

Theorem mk2_9_13_comparison_graph_of_cutoff_solution
    (F : X -> Z 1%N) (G : X -> Z 2%N) (Dphi : HH -> Hom HH R^o) :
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
  (forall x, has_norm_higher_differential (N k) (fun d => ev d) (fun d => ZN d) setT chi 1%N x (F x)) ->
  (forall x, has_norm_higher_differential (N k) (fun d => ev d) (fun d => ZN d) setT chi 2%N x (G x)) ->
  (forall x, ZN 1%N (F x) <= c1) -> (forall x, ZN 2%N (G x) <= c2) ->
  (forall x, C x -> N l (u x) <= cp*Lambda*s) ->
  (forall x, C x -> euclidean_operator_norm (diff_u x) <= Lambda) ->
  (forall x, N k x <= 2*s -> UZN 2%N (UJ 2%N x) <= Lambda/(32*s)) ->
  (forall H, has_norm_differential NH abs setT Phi H (Dphi H)) ->
  (forall theta, is_elliptic_system_test B theta ->
    is_measure_integral (@euclidean_lebesgue_measure R k)
      (real_total_integrand (fun x => Dphi (diff_u x) (@current_map_differential R k l setT theta x))) 0%E) ->
  exists (Dv : X -> HH) (D2v : X -> Hom X HH),
    (forall x, has_norm_differential (N k) (N l) setT v x (Dv x)) /\
    (forall x, has_norm_differential (N k) (@euclidean_operator_norm R k l) setT Dv x (D2v x)) /\
    (forall x, N l (v x) <= s/16) /\
    (forall x a, N l (Dv x a) <= (cstar*Lambda)*N k a) /\
    (forall x a b, N l (D2v x a b) <= (cstar*Lambda/s)*(N k a*N k b)) /\
    ((16*s)%:E <= federer1959_reach M)%E /\
    (@mk2_height_curvature_bound R n k M <= ((16*s)^-1)%:E)%E /\
    (forall z, M z -> N k (p z) < 3*s/2 -> @allard_is_finite_mean_curvature R n k M z 0) /\
    forall z, cyl z ->
      [ /\ federer1959_unp M z,
        (federer1959_distance M z <= (17*s/16)%:E)%E &
        N k (p (federer1959_nearest_point M z)) < 3*s/2 ].
Proof.
move=> s0 cp0 c10 c20 Lambda0 small is_j is_i orth split_coord pp qq pq plane
  smooth_chi smooth_u plateau outside range chi_first chi_second first_chi second_chi
  height first_u second_u diff_Phi equation.
have [Dchi [D2chi [Du [D2u [dc [ddc [bc [bbc [du [ddu [bu bbu]]]]]]]]]]] :=
  mk2_9_13_comparison_derivative_fields s0 smooth_u chi_first chi_second first_chi second_chi first_u second_u.
exact: (@mk2_9_13_comparison_cutoff_graphs R k l p q T s cp c1 c2 Lambda u chi Dchi D2chi Du D2u Dphi
  s0 cp0 c10 c20 Lambda0 small is_j is_i orth split_coord pp qq pq plane smooth_chi smooth_u
  plateau outside range dc ddc bc bbc du ddu height bu bbu diff_Phi equation).
Qed.

End DecayComparisonDerivativeFields.
