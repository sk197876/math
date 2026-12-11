(** Federer (1969), 4.2.11, printed pp. 408–409, in parameter form. Let
    E be a subset of R^n with I^m_1(E) = 0, 0 < m < n, and p in
    O*(n,m+1). For (theta_n x L^(m+1)) almost all (s,y) the following
    holds for V = s(p^{-1}{y}): whenever c in V and alpha, beta are
    linear maps vanishing on V - c, the image of
    {x in E : alpha(x-c) <> 0} under x |-> c + beta(x-c)/alpha(x-c)
    is H^m null. By 4.2.4 every projection with centre V has this form.
    The degree k = m+1 is a free variable with k = m+1, so that the
    theorem applies to p in O*(n,n-d) with d = n-m-1. The proof reduces
    E to a Borel hull (2.10.5(1)), applies the Fubini step of
    ProjectionNullImageFubini.v, and represents the image through the
    locally Lipschitzian chart map of ProjectionNullImageRational.v. *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets
  reals constructive_ereal topology num_normedtype pseudometric_normed_Zmodule
  normed_module.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct
  InnerMetric
  InnerNorm InnerNormedTopology HilbertFormCompactness NormDifferentialUP
  NormFiniteLinearBound Hom AdjointUP AdjointLaws FiniteCoordinates
  CoordinateProjection EuclideanCoordinateTopology
  EuclideanProjectionSpace EuclideanProjectionMetric
  EuclideanOrthogonalInvariantMeasures OrthogonalInjectionSpaces
  OrthogonalGroupTopology LinearGroupTopology LinearGroupSealed
  HomogeneousSpaceUP CompactGroupHaarNormalisation IntegralGeometricMeasure
  EuclideanLebesgueDimensions LipschitzUP HausdorffMeasure NullLipschitzArea
  MeasureUP MeasureBasic MeasureAlmostUP MeasureAlmostBasic ProductMeasure
  ProductSections BorelRegularMeasureUP TopologicalBorel
  IsotropyGroupTopology TensorUP
  ProjectionNullImageChart ProjectionNullImageRational
  ProjectionNullImageParameter ProjectionNullImageFubini.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Import numFieldTopology.Exports numFieldNormedType.Exports.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

(** Source for [core_functional_vector]: a linear functional on R^k is
    the inner product with a vector, Federer 1.7.1, p. 28, supporting
    4.2.11, p. 409. *)
Lemma core_functional_vector (R : realType) (k : nat)
    (f : {linear R_n R k -> R^o}) (w : R_n R k) :
  f w = euclidean_inner_product [ffun i => f (@coordinate_basis R k i)] w.
Proof.
rewrite -{1}(euclidean_coordinate_expansion w) linear_sum.
rewrite /euclidean_inner_product; apply: eq_bigr=> i _.
by rewrite linearZ /= ffunE mulrC.
Qed.

(** Source for [core_affine_lipschitz]: an affine map w |-> c + f(w)
    of R^k into R^n is Lipschitzian, Federer 3.1.1, p. 210, supporting
    4.2.11, p. 409. *)
Lemma core_affine_lipschitz (R : realType) (k n : nat)
    (c : R_n R n) (f : {linear R_n R k -> R_n R n}) :
  exists L, is_metric_lipschitz_bound setT
    (fun w : inner_metric_space (@euclidean_inner_productP R k) =>
      (c + f w : inner_metric_space (@euclidean_inner_productP R n))) L.
Proof.
have [C [hC hB]] := @norm_finite_linear_bounded R (R_n R k) (R_n R n)
  (inner_norm (@euclidean_inner_productP R k))
  (inner_norm (@euclidean_inner_productP R n))
  (inner_norm_real_norm (@euclidean_inner_productP R k))
  (inner_norm_real_norm (@euclidean_inner_productP R n))
  k (@coordinate_basis R k) (@coordinate_basisP R k) (hom_of_linear f).
exists C; split=> // x y _ _.
rewrite !inner_metric_distanceE.
have -> : c + f x - (c + f y) = f (x - y).
  by rewrite opprD addrACA subrr add0r linearB.
exact: (hB (x - y)).
Qed.

(** Source for [core_projection_section]: p o p* = 1 for p in O*(n,k),
    Federer 1.7.4, p. 30, supporting 4.2.11, p. 409. *)
Lemma core_projection_section (R : realType) (n k : nat)
    (Q : orthogonal_projection_metric_space R n k) :
  exists h : {linear R_n R k -> R_n R n},
    forall w, euclidean_projection_linear Q (h w) = w.
Proof.
have [h [hh hadj]] := orthogonal_projection_map_projection Q.
exists h=> w; apply: (inner_vectors_ext (@euclidean_inner_productP R k))=> z.
by rewrite hadj hh.
Qed.

Section CoreNull.
Variable R : realType.
Variable n : nat.
Local Notation hBn := (@euclidean_inner_productP R n).
Local Notation hbn := (@coordinate_basisP R n).
Local Notation O := (euclidean_orthogonal_group R n).
Local Notation En := (inner_metric_space hBn).
Variables (mulO : O -> O -> O) (invO : O -> O) (eO : O).
Hypothesis hO : is_subgroup_restriction (linear_group_mul hBn hbn)
  (linear_group_inv hBn hbn) (linear_group_unit hBn hbn) O mulO invO eO.
Variable theta : set O -> \bar R.
Hypothesis htheta : is_normalised_haar_measure mulO theta.
Hypothesis hth : is_measure theta.

(** Source for [central_image]: the image
    {c + beta(x-c)/alpha(x-c) : x in E, alpha(x-c) <> 0}, which equals
    f(E cap dmn f) for a projection f with centre V by 4.2.4, Federer
    p. 401, supporting 4.2.11, p. 409. *)
Definition central_image (c : En) (alpha : {linear R_n R n -> R^o})
    (beta : {linear R_n R n -> R_n R n}) (E : set En) : set En :=
  (fun x => c + (alpha (x - c))^-1 *: beta (x - c)) @`
    [set x | E x /\ alpha (x - c) != 0].

(** Source for [projection_null_image_parameters]: Federer 4.2.11,
    pp. 408–409, in the parameters (s,y) of 2.7.16(7), with the
    projections in the formula of 4.2.4. *)
Theorem projection_null_image_parameters (m k : nat) (hk : k = m.+1)
    (hmn : (m <= n)%N) (p : orthogonal_projection_metric_space R n k)
    (E : set En) :
  (0 < m)%N -> @integral_geometric_measure R n m hmn 1 E = 0%E ->
  measure_almost_everywhere
    (product_measure hth (@euclidean_lebesgue_is_measure R k))
    [set z | forall (c : En) (alpha : {linear R_n R n -> R^o})
        (beta : {linear R_n R n -> R_n R n}),
      euclidean_projection_linear (orbit_map (orthogonal_projection_action
        (@euclidean_inner_productP R k) hBn hbn hO) p z.1) c = z.2 ->
      (forall w, euclidean_projection_linear (orbit_map
        (orthogonal_projection_action (@euclidean_inner_productP R k)
          hBn hbn hO) p z.1) w = 0 -> alpha w = 0 /\ beta w = 0) ->
      @hausdorff_measure R En m (central_image c alpha beta E) = 0%E].
Proof.
move=> hm0 hE; subst k.
have hr := @integral_geometric_measure_borel_regular R n m hmn 1 (lexx _).
have [A [hEA [hA hIEA]]] := borel_regular_cover hr E.
have hIA : @integral_geometric_measure R n m hmn 1 A = 0%E by rewrite -hIEA.
have hJ := @chart_parameter_joint_null R n mulO invO eO hO theta htheta hth m p
  hmn A hm0 hA hIA.
apply: (measure_almost_everywhere_mono
  (product_measure_is_measure hth (@euclidean_lebesgue_is_measure R m.+1)) _
    hJ).
move=> [s y] hN c alpha beta hc hker.
rewrite /= in hN.
set Q := orbit_map _ p s in hc hker.
have [h hh] := core_projection_section (Q : orthogonal_projection_metric_space
  R n m.+1).
pose a := [ffun i => linear_comp alpha h (@coordinate_basis R m.+1 i)].
have ha w : alpha (h w) = euclidean_inner_product a w.
  exact: (core_functional_vector (linear_comp alpha h) w).
pose N := product_vertical_section (chart_parameter_hit hO p A) (s, y).
have [L hL] := core_affine_lipschitz c (linear_comp beta h).
pose S := rational_chart_map a @`
  (N `&` [set v | euclidean_inner_product a (chart_generator v) != 0]).
have hS : @hausdorff_measure R (inner_metric_space (@euclidean_inner_productP
  R m.+1))
    m S = 0%E by exact: rational_chart_null_image.
have hLS := null_hausdorff_lipschitz_image hL hS.
apply: (measure_null_subset (@hausdorff_measure_is_measure R En m) _ hLS).
move=> _ [x [hEx hax] <-].
have hw0 : euclidean_projection_linear Q (x - c) != 0.
  apply/eqP=> h0; have := (hker _ h0).1; by move/eqP: hax.
have [v [t [ht0 hwt]]] := chart_generator_onto hw0.
have hz : euclidean_projection_linear Q
    (x - c - h (euclidean_projection_linear Q (x - c))) = 0.
  by rewrite linearB hh subrr.
have [hza hzb] := hker _ hz.
have hxa : alpha (x - c) = t * euclidean_inner_product a (chart_generator v).
  move: hza; rewrite linearB=> /eqP; rewrite subr_eq0=> /eqP ->.
  by rewrite hwt !linearZ ha.
have hxb : beta (x - c) = t *: beta (h (chart_generator v)).
  move: hzb; rewrite linearB=> /eqP; rewrite subr_eq0=> /eqP ->.
  by rewrite hwt !linearZ.
have hav : euclidean_inner_product a (chart_generator v) != 0.
  by apply/eqP=> h0; move: hax; rewrite hxa h0 mulr0 eqxx.
exists (rational_chart_map a v).
  exists v=> //; split=> //.
  exists x; split; first exact: hEA.
  have hqx : euclidean_projection_linear Q x - y = t *: chart_generator v.
    by rewrite -hwt linearB hc.
  have hk0 := (chart_projection_kernel v _).2 (ex_intro _ t hqx).
  by move: hk0; rewrite linearB=> /eqP; rewrite subr_eq0=> /eqP.
rewrite /rational_chart_map /= !linearZ /=.
congr (c + _); rewrite hxa hxb scalerA.
by rewrite invfM mulrAC mulVf // mul1r.
Qed.
End CoreNull.
