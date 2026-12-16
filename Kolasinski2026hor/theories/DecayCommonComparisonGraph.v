(** Kolasiński, Remark 9.11 and Lemma 9.13. Choose the cutoff before
    the small slope tolerance and apply it to the given comparison
    solution. The output graph keeps the original area equation
    where the cutoff equals one. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp classical_sets
  functions reals ereal topology ring lra.
From Federer Require Import TensorUP Hom GrassmannAbbreviations EuclideanInnerProduct InnerMetric InnerNorm
  EuclideanHomInnerCharts RealNormUP HilbertFormCompactness NormRegularity NormDifferentialUP
  ContinuousMultilinearSealed ContinuousMultilinearNorm RegularityStatement CurrentMapDifferential
  MetricClosedBalls CoveringFamilyUP EuclideanHomOperator FiniteInnerSmoothSubmanifoldUP
  EuclideanLebesgueDimensions MeasureUP MeasureIntegralUP SummableRealFunctionUP EllipticSystemForms ExtendedRealBounds.
From Federer1959 Require Import ReachDefinition NearestPointDisplacements NearestPointContinuity.
From Allard Require Import AllardGrassmann AllardFiniteMeanCurvature.
From MK2 Require Import Section8LemmaSetting HeightCylinderGeometry HeightCurvatureBound AreaIntegrand
  DecayRadialCutoff DecayComparisonCutoff DecaySetupScalars DecayComparisonFrame DecayComparisonGraphFromEstimates.
From Federer Require Import EuclideanRectangularAdjoint.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section DecayCommonComparisonGraph.
Variables (R : realType) (m l : nat).
Local Notation n := (m+l)%N.
Local Notation E d := (R_n R d).
Local Notation IP d := (@euclidean_inner_productP R d).
Local Notation X d := (inner_metric_space (IP d)).
Local Notation N d := (inner_norm (IP d)).
Local Notation GN d := (inner_norm_real_norm (IP d)).
Local Notation abs := (fun z : R^o => `|z|).
Local Notation H := (Hom (E m) (E l)).
Local Notation NH := (inner_norm (@euclidean_hom_inner_productP R m l)).
Local Notation GA := (projection_grassmann R n m).
Local Notation O t := (@metric_open_ball R (X m) 0 t).
Local Notation B t := (@metric_closed_ball R (X m) 0 t).
Local Notation U t := [set x : E m | N m (x-0) < t].
Local Notation jet r v := (@regularity_jet R m (E l) _ (IP l) (U r) v 2%N).
Local Notation size := (@ContinuousMultilinear.norm R 2%N (E m) (E l) (N m) (N l) (GN m) (GN l)).
Local Notation D r v := (@current_map_differential R m l (U r) v).
Local Notation op := (@euclidean_operator_norm R m l).
Local Notation cp := (@mk2_9_2_pinning_constant R m).

Theorem mk2_9_13_cutoff_graph_of_common_solution :
  exists (cstar : R) (chi : X m -> R^o),
    cp <= cstar /\
    (norm_class_all_orders (GN m) (@scalar_absolute_value_norm R) setT chi /\
     (forall x, N m x <= 3/2 -> chi x = 1) /\
     (forall x, 7/4 < N m x -> chi x = 0)) /\
    forall (T : GA) (p : Hom (E n) (E m)) (q : Hom (E n) (E l))
      (s Lambda : R) (u : X m -> X l) (dPhi : H -> Hom H R^o),
      0 < s -> 0 <= Lambda -> cstar*Lambda <= 1/16 -> mk2_8_2_projections T p q ->
      norm_class_all_orders (GN m) (GN l) (U (32*s)) u ->
      (forall x, B (4*s) x -> N l (u x) <= cp*Lambda*s) ->
      (forall x y, B (4*s) x -> B (2*s) y -> op (D (32*s) u x)+(32*s)*size (jet (32*s) u y) <= Lambda) ->
      (forall L, has_norm_differential NH abs setT (@mk2_7_2_area_integrand R m l) L (dPhi L)) ->
      (forall theta, is_elliptic_system_test (U ((32*s)/4)) theta ->
        is_measure_integral (@euclidean_lebesgue_measure R m)
          (real_total_integrand (fun x => dPhi (D (32*s) u x) (@current_map_differential R m l setT theta x))) 0%E) ->
      let j := euclidean_rectangular_adjoint p in let i := euclidean_rectangular_adjoint q in
      let v := @mk2_9_11_comparison_cutoff R m l s chi u in
      let M := (fun x : X m => (j x+i (v x) : X n)) @` setT in
      norm_class_all_orders (GN m) (GN l) setT v /\
      (forall x, N m x <= 3*s/2 -> v x=u x) /\
      exists (Dv : E m -> H) (D2v : E m -> Hom (E m) H),
        (forall x, has_norm_differential (N m) (N l) setT v x (Dv x)) /\
        (forall x, has_norm_differential (N m) op setT Dv x (D2v x)) /\
        (forall x, N l (v x) <= s/16) /\
        (forall x a, N l (Dv x a) <= cstar*Lambda*N m a) /\
        (forall x a b, N l (D2v x a b) <= (cstar*Lambda/s)*(N m a*N m b)) /\
        ((16*s)%:E <= federer1959_reach M)%E /\
        (@mk2_height_curvature_bound R n m M <= ((16*s)^-1)%:E)%E /\
        (forall z, M z -> N m (p z) < 3*s/2 -> @allard_is_finite_mean_curvature R n m M z 0) /\
        forall z, @mk2_closed_cylinder R n m T (0:X n) s s z ->
          [ /\ federer1959_unp M z,
            (federer1959_distance M z <= (17*s/16)%:E)%E &
            N m (p (federer1959_nearest_point M z)) < 3*s/2 ].
Proof.
have [chi [F [G [c1 [c2 [range plateau _ _ [smooth_chi [outside [first_chi second_chi sup1 sup2 _]]]]]]]]] :=
  @mk2_9_2_radial_cutoff R m.
pose abs_norm := @scalar_absolute_value_norm R.
pose cutoff_norm j := @ContinuousMultilinear.norm R j (E m) R^o (N m) abs (GN m) abs_norm.
have first_bound x : cutoff_norm 1%N (F x) <= c1.
  rewrite -lee_fin -sup1; apply: extended_real_sup_upper; by exists x.
have second_bound x : cutoff_norm 2%N (G x) <= c2.
  rewrite -lee_fin -sup2; apply: extended_real_sup_upper; by exists x.
have first0 := real_seminorm_nonnegative (continuous_multilinear_norm_is_norm abs_norm
  (@ContinuousMultilinear.laws R 1%N (E m) R^o (N m) abs (GN m) abs_norm)).1 (F 0).
have second0 := real_seminorm_nonnegative (continuous_multilinear_norm_is_norm abs_norm
  (@ContinuousMultilinear.laws R 2%N (E m) R^o (N m) abs (GN m) abs_norm)).1 (G 0).
have c10 := le_trans first0 (first_bound 0).
have c20 := le_trans second0 (second_bound 0).
have cp0 := ltW (@mk2_9_2_pinning_constant_positive R m).
pose cstar := (1+c1+c2)*(3+cp).
exists cstar, chi; split; first by rewrite /cstar; nra.
split; first by split=> //; split.
move=> T p q s Lambda u dPhi s0 Lambda0 small frame smooth_u values joint actual equation j i v M.
have equal t : O t=U t.
  by apply/seteqP; split=> x; rewrite /metric_open_ball /mkset metric_sym inner_metric_distanceE.
have [_ [_ [orth [split_z [jp [iq [pi0 [_ plane]]]]]]]] := mk2_9_2_comparison_frame frame.
have [j_orth [i_orth _]] := mk2_9_2_comparison_frame frame.
have apply_graph := @mk2_9_13_comparison_graph_from_decay_estimates R m l p q T
  s c1 c2 cp Lambda u chi F G dPhi s0 cp0 c10 c20 Lambda0 small j_orth i_orth orth split_z
  jp iq pi0 plane smooth_chi.
rewrite !equal in apply_graph.
have graph := apply_graph smooth_u plateau outside range first_chi second_chi first_bound second_bound
  values joint actual equation.
have norm_set : U (32*s) = [set x : E m | N m x < 32*s].
  by apply/seteqP; split=> x; rewrite /mkset subr0.
have norm_smooth : norm_class_all_orders (GN m) (GN l) [set x : E m | N m x < 32*s] u.
  by rewrite -norm_set.
have [smooth_v agrees _] := @mk2_9_11_comparison_cutoff_properties R m l s chi u s0 smooth_chi norm_smooth plateau outside.
split; first exact smooth_v.
split; first exact agrees.
exact graph.
Qed.

End DecayCommonComparisonGraph.
