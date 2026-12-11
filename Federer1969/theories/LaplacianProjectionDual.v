(** Federer (1969), 5.2.10, p. 546: "From 1.7.4 and 2.7.16(6) we see
    that O*(m,1) = (wedge^1 R^m) /\ {xi : |xi| = 1} and
      int_{O*(m,1)} |xi(w)| dH^(m-1) xi = beta_1(m,1) H^(m-1)(S^(m-1)) |w|
    for w in R^m", and, for w <> 0,
      int_{O*(m,1)} log|xi(w)| dH^(m-1) xi
        = H^(m-1)(S^(m-1)) log|w| + int_{O*(m,1)} log|xi(e_1)| dH^(m-1) xi.
    Here O*(m,1) is the set [euclidean_orthogonal_projections R m 1] of
    orthogonal projections in Hom(R^m, R^1), with the Euclidean metric of
    the inner product of 1.7.9 on Hom(R^m, R^1) (3.2.28(1)); Federer's
    Hom(R^m, R) is Hom(R^m, R^1), and |xi(w)| is the norm of xi(w) in
    R^1. The map u |-> [w |-> w . u] is an isometry of R^m onto
    Hom(R^m, R^1) carrying S^(m-1) onto O*(m,1); hence the integrals are
    those of LaplacianProjectionSphere.v. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals constructive_ereal topology lra ring.
From Federer Require Import Hom GrassmannAbbreviations FiniteCoordinates
  EuclideanInnerProduct InnerProductUP InnerNorm InnerMetric
  HilbertFormCompactness OrthogonalMaps AdjointUP OrthogonalEuclidean
  CoordinateProjection EuclideanCoordinateMetric EuclideanCoordinateTopology
  EuclideanStiefelInnerSplitting HomInner HomInnerCoordinates
  EuclideanHomInnerCharts EuclideanOrthogonalInvariantMeasures
  HausdorffMeasure HausdorffIsometricBijection MeasureUP MeasurePushforward
  MeasureIntegralUP MeasureSubsetIntegral MeasureIntegralGraphEquivalence
  PartialFunctionUP PartialFunctionPrecomposition SummableRealFunctionUP
  RealSubsetIntegralGraph InjectivePushforwardIntegral RealExponentialSealed
  ProjectionBeta LaplacianConvolutionCritical LaplacianProjectionSphere.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section ProjectionDual.
Variable R : realType.
Variable m : nat.
Local Notation X := (R_n R m).
Local Notation Y := (R_n R 1).
Local Notation ip := (@euclidean_inner_productP R m).
Local Notation dot := (@euclidean_inner_product R m).
Local Notation N := (inner_norm ip).
Local Notation ipY := (@euclidean_inner_productP R 1).
Local Notation dotY := (@euclidean_inner_product R 1).
Local Notation NY := (inner_norm ipY).
Local Notation M := (inner_metric_space ip).
Local Notation H := (@hausdorff_measure R M (m - 1)).
Local Notation hH := (@hausdorff_measure_is_measure R M (m - 1)).
Local Notation HomXY := (Hom X Y).
Local Notation ipH := (@euclidean_hom_inner_productP R m 1).
Local Notation MH := (inner_metric_space ipH).
Local Notation HH := (@hausdorff_measure R MH (m - 1)).
Local Notation Ostar := (euclidean_orthogonal_projections R m 1).
Local Notation S := ([set u : X | N u = 1]).
Local Notation cut F := (fun u : X => if pselect (S u) then F u else 0).
Local Notation e := (@coordinate_basis R m).
Local Notation log := (@RealExponential.logarithm R).

(** Source for [dual_map_linear]: Federer 1.7.4, p. 30: w |-> w . u is
    linear. *)
Lemma dual_map_linear (u : X) :
  linear (fun w : X => ([ffun _ => dot w u] : Y)).
Proof.
move=> a x y; apply/ffunP=> k; rewrite !ffunE.
by rewrite (inner_bilinear ip).1.
Qed.

(** Source for [dual_functional]: Federer 1.7.4, p. 30, the covector
    w |-> w . u of Hom(R^m, R^1) corresponding to u in R^m. *)
Definition dual_functional (u : X) : HomXY :=
  @HomMap R X Y _ (introT (asboolP _) (dual_map_linear u)).

(** Source for [dual_coordinates]: Federer 1.7.4, p. 30: the vector of
    R^m with coordinates xi(e_i). *)
Definition dual_coordinates (xi : HomXY) : X := [ffun i => xi (e i) ord0].

(** Source for [dual_functionalE]: Federer 1.7.4, p. 30. *)
Lemma dual_functionalE (u w : X) : dual_functional u w = [ffun _ => dot w u].
Proof. by []. Qed.

(** Source for [dual_functionalK]: Federer 1.7.4, p. 30: the
    coordinates of w |-> w . u are those of u. *)
Lemma dual_functionalK : cancel dual_functional dual_coordinates.
Proof.
move=> u; apply/ffunP=> i.
by rewrite !ffunE (inner_symmetric ip) euclidean_inner_basis.
Qed.

(** Source for [dual_coordinatesK]: Federer 1.7.4, p. 30: every member
    of Hom(R^m, R^1) is w |-> w . u for some u. *)
Lemma dual_coordinatesK : cancel dual_coordinates dual_functional.
Proof.
move=> xi; apply: hom_ext=> w; apply/ffunP=> k.
rewrite dual_functionalE ffunE (ord1 k).
rewrite -{2}(euclidean_coordinate_expansion w) -hom_as_linearE linear_sum.
rewrite sum_ffunE /euclidean_inner_product; apply: eq_bigr=> i _.
by rewrite linearZ !ffunE hom_as_linearE.
Qed.

(** Source for [norm_one_const]: the norm of (a) in R^1 is |a|. *)
Lemma norm_one_const (a : R) : NY ([ffun _ => a] : Y) = `|a|.
Proof.
apply: (inner_norm_value ipY); first exact: normr_ge0.
rewrite /euclidean_inner_product big_ord1 !ffunE.
by rewrite real_normK ?num_real // expr2.
Qed.

(** Source for [dual_functional_norm]: Federer 1.7.9, p. 35: the
    Euclidean norm of w |-> w . u is |u|. *)
Lemma dual_functional_norm (u : X) : inner_norm ipH (dual_functional u) = N u.
Proof.
apply: (inner_norm_value ipH); first exact: inner_norm_nonnegative.
rewrite (inner_norm_sqr ip) /euclidean_hom_inner_product.
rewrite (@hom_inner_orthonormal_sum R X Y _ _ ip ipY
  m (@coordinate_basis R m) (@coordinate_basisP R m)
  m (@coordinate_basis R m) (@coordinate_basisP R m)
  (@euclidean_coordinate_orthonormal_family R m)).
rewrite {1}/euclidean_inner_product; apply: eq_bigr=> i _.
rewrite !dual_functionalE /euclidean_inner_product big_ord1 !ffunE.
by rewrite -/(dot (e i) u) (inner_symmetric ip) euclidean_inner_basis.
Qed.

(** Source for [dual_functional_sub]: Federer 1.7.4, p. 30. *)
Lemma dual_functional_sub (x y : X) :
  dual_functional (x - y) = dual_functional x - dual_functional y.
Proof.
apply: hom_ext=> w.
rewrite [in RHS]hom_addE.
rewrite (_ : - dual_functional y = (-1) *: dual_functional y); last first.
  by rewrite scaleN1r.
rewrite hom_scaleE scaleN1r !dual_functionalE.
apply/ffunP=> k; rewrite !ffunE /euclidean_inner_product -sumrB.
by apply: eq_bigr=> i _; rewrite !ffunE mulrBr.
Qed.

(** Source for [dual_functional_isometry]: Federer 1.7.9, p. 35: the map
    u |-> [w |-> w . u] is an isometry of R^m onto Hom(R^m, R^1). *)
Lemma dual_functional_isometry (x y : M) :
  mdist (dual_functional x : MH) (dual_functional y) = mdist x y.
Proof.
rewrite !inner_metric_distanceE -dual_functional_sub.
exact: dual_functional_norm.
Qed.

(** Source for [dual_hausdorff_pushforward]: Federer 2.10.11, p. 176:
    the isometry u |-> [w |-> w . u] carries H^(m-1) on R^m to H^(m-1) on
    Hom(R^m, R^1). *)
Lemma dual_hausdorff_pushforward :
  measure_pushforward (dual_functional : M -> MH) H = HH.
Proof.
apply: funext=> B; rewrite /measure_pushforward.
rewrite -(@hausdorff_bijective_isometry_invariance R M MH dual_functional
  dual_coordinates dual_functionalK dual_coordinatesK
  dual_functional_isometry).
congr (HH _); apply/seteqP; split=> xi.
  by move=> [u hu <-].
by move=> hxi; exists (dual_coordinates xi)=> //; rewrite /preimage /=
  dual_coordinatesK.
Qed.

(** Source for [dual_projection]: Federer 5.2.10, p. 546, from 1.7.4:
    w |-> w . u belongs to O*(m,1) if and only if |u| = 1. *)
Lemma dual_projection (u : X) : Ostar (dual_functional u) <-> N u = 1.
Proof.
rewrite euclidean_orthogonal_projectionsE; split.
  move=> [f [hO hA]].
  pose v := f [ffun _ => 1].
  have hvu : v = u.
    apply/ffunP=> i; rewrite -euclidean_inner_basis -[RHS]euclidean_inner_basis.
    rewrite (inner_symmetric ip u) -hA hom_as_linearE dual_functionalE.
    by rewrite /euclidean_inner_product big_ord1 !ffunE mul1r.
  apply: (inner_norm_value ip); first exact: ler01.
  rewrite -hvu /v hO /euclidean_inner_product big_ord1 !ffunE.
  by rewrite !expr1n mulr1.
move=> hu.
have hl : linear (fun x : Y => x ord0 *: u).
  by move=> a x y; rewrite !ffunE scalerDl scalerA.
pose f := hom_as_linear (@HomMap R Y X _ (introT (asboolP _) hl)).
exists f; split.
  move=> x y; rewrite !hom_as_linearE /= dot_scalel (inner_symmetric ip).
  rewrite dot_scalel -(inner_norm_sqr ip) hu expr1n mulr1.
  by rewrite /euclidean_inner_product big_ord1 mulrC.
move=> x y; rewrite !hom_as_linearE /= dot_scalel (inner_symmetric ip u y).
by rewrite {1}/euclidean_inner_product big_ord1 ffunE.
Qed.

(** Source for [dual_integral]: Federer 2.4.18, p. 90, with 2.10.11,
    p. 176: integrals over Hom(R^m, R^1) with respect to H^(m-1) are
    integrals over R^m of the composition with u |-> [w |-> w . u]. *)
Lemma dual_integral (G : HomXY -> R) (a : \bar R) :
  is_measure_integral H (real_total_integrand (fun u => G (dual_functional u)))
    a ->
  is_measure_integral HH (real_total_integrand G) a.
Proof.
move=> hi.
have hInj : injective (dual_functional : M -> MH) := can_inj dual_functionalK.
have h := (@injective_pushforward_integral_iff R M MH H hH dual_functional
  (real_total_integrand G) hInj a).1.
rewrite dual_hausdorff_pushforward in h; apply: h.
apply: (measure_integral_graph_equivalent _ hi)=> x y.
change (partial_function_graph (real_total_integrand
    (fun u => G (dual_functional u))) x y <->
  partial_function_graph (real_total_integrand G) (dual_functional x) y).
by rewrite !real_total_integrand_graph.
Qed.

(** Source for [dual_sphere_integral]: Federer 5.2.10, p. 546: an
    integral over S^(m-1) of phi(|w . u|) is the integral over O*(m,1)
    of phi(|xi(w)|). *)
Lemma dual_sphere_integral (phi : R -> R) (w : X) (a : \bar R) :
  is_measure_integral H (real_total_integrand (cut (fun u => phi `|dot w u|)))
    a ->
  is_measure_subset_integral HH Ostar
    (real_total_integrand (fun xi : HomXY => phi (NY (xi w)))) a.
Proof.
move=> hi.
apply/(@real_subset_integral_total R _ HH Ostar _
  (fun xi => if pselect (Ostar xi) then phi (NY (xi w)) else 0)).
- by move=> xi hxi; case: pselect.
- by move=> xi hxi; case: pselect.
apply: dual_integral; move: hi.
congr (is_measure_integral _ (real_total_integrand _) _).
apply: funext=> u /=.
have -> : Ostar (dual_functional u) = (N u = 1).
  by apply: propext; exact: dual_projection.
by rewrite norm_one_const.
Qed.

(** Source for [federer_5_2_10_projection_integral]: Federer 5.2.10,
    p. 546, from 1.7.4 and 2.7.16(6):
      int_{O*(m,1)} |xi(w)| dH^(m-1) xi = beta_1(m,1) H^(m-1)(S^(m-1)) |w|
    for w in R^m. *)
Theorem federer_5_2_10_projection_integral (hm : (0 < m)%N) (w : X) :
  is_measure_subset_integral HH Ostar
    (real_total_integrand (fun xi : HomXY => NY (xi w)))
    (@projection_beta R m 1 hm 1%:E * sphere_mass R m * N w)%:E.
Proof. exact: (dual_sphere_integral (phi := id) (sphere_dot_abs_integral hm w)).
Qed.

(** Source for [federer_5_2_10_log_projection_integral]: Federer 5.2.10,
    p. 546: int_{O*(m,1)} log|xi(e_1)| dH^(m-1) xi exists, and
      int_{O*(m,1)} log|xi(w)| dH^(m-1) xi
        = H^(m-1)(S^(m-1)) log|w| + int_{O*(m,1)} log|xi(e_1)| dH^(m-1) xi
    for w <> 0. *)
Theorem federer_5_2_10_log_projection_integral (hm : (0 < m)%N) :
  exists c : R,
    is_measure_subset_integral HH Ostar
      (real_total_integrand (fun xi : HomXY => log (NY (xi (e (Ordinal hm))))))
      c%:E /\
    forall w : X, w != 0 ->
      is_measure_subset_integral HH Ostar
        (real_total_integrand (fun xi : HomXY => log (NY (xi w))))
        (sphere_mass R m * log (N w) + c)%:E.
Proof.
have [c hc] := @sphere_log_coordinate R m (Ordinal hm).
exists c; split.
  apply: (dual_sphere_integral (phi := log)); move: hc.
  congr (is_measure_integral _ (real_total_integrand _) _).
  apply: funext=> u /=.
  by rewrite (inner_symmetric ip) euclidean_inner_basis.
move=> w hw.
exact: (dual_sphere_integral (phi := log) (sphere_log_dot hm hw hc)).
Qed.
End ProjectionDual.
