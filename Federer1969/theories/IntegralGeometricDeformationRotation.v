(** Federer (1969), 4.2.13, p. 410: the choice of the rotation t in
    O(n) in the proof of Lemma 4.2.13.  After the reduction to eps = 1
    by mu_eps, Federer uses 4.2.12, p. 409: since I^m_1(E) = 0, for
    (theta_n x L^n) almost all (t, a) the set
    sigma_m[tau_a(t(E)) cap dmn sigma_m] has H^m measure 0.  Here 4.2.12
    is applied to mu_(1/eps)(E), which is I^m_1 null by the projection
    criterion of 2.10.5, p. 173, and the homothety law of the projected
    volumes (3.2.26(2), p. 261); Fubini's theorem (2.6.2, p. 117) gives
    a rotation t for which L^n almost every a is good, theta_n(O(n)) = 1
    (2.7.16, p. 139) being positive.  The rotation is returned as the
    pair g = t, gi = t^-1 of orthogonal maps used in
    IntegralGeometricDeformationMap.v. *)
From mathcomp Require Import all_boot all_order all_algebra boolp functions
  classical_sets reals constructive_ereal topology.
From Federer Require Import Hom RealNormUP NormMetric InnerNorm InnerMetric
  HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct
  FiniteCoordinates LipschitzUP LipschitzBasic MetricLocalLipschitzContinuity
  IsotropyGroupTopology LinearGroupSealed OrthogonalGroupTopology
  OrthogonalGroupHaarMeasure UnitSphereOrthogonalAction
  EuclideanOrthogonalInvariantMeasures CompactGroupHaarNormalisation
  MeasureUP MeasureBasic MeasureAlmostUP MeasureAlmostBasic ProductMeasure
  ProductSections ProductNullSections EuclideanLebesgueDimensions
  HausdorffMeasure IntegralGeometricMeasure IntegralGeometricNullSets
  ProjectedVolumeMeasurability ProjectedVolumeBounds
  OrthogonalProjectionProbability IntegralGeometricSimilarityGauge
  EuclideanProjectionMetric TopologicalBorel CubicalRetraction
  CubicalProjectionNullHaar CubicalProjectionNull
  IntegralGeometricDeformationMap.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section IntegralGeometricDeformationRotation.
Variable R : realType.
Variable n : nat.
Local Notation X := (R_n R n).
Local Notation hBn := (@euclidean_inner_productP R n).
Local Notation hbn := (@coordinate_basisP R n).
Local Notation NX := (inner_norm hBn).
Local Notation hNX := (inner_norm_real_norm hBn).
Local Notation XT := (real_norm_metric_space hNX).
Local Notation E := (inner_metric_space hBn).
Local Notation om := (@orthogonal_element_map R X _ hBn n _ hbn).
Local Notation u := (@cubical_retraction_weight R n).
Local Notation sigma := (@cubical_retraction R n).
Local Notation Leb := (@euclidean_lebesgue_measure R n).

(** Source for [integral_geometric_homothety_lipschitz]: the homothety
    [x |-> 0 + r x] of R^n, carried from the norm metric to the
    Euclidean metric, is Lipschitzian; supporting the reduction by
    mu_eps in Federer 4.2.13, p. 410. *)
Lemma integral_geometric_homothety_lipschitz (r : R) :
  @is_metric_lipschitz R XT E setT (fun x : XT => (0 + r *: x : E)).
Proof.
exists (`|r| + 1); split; first by rewrite ltr_pwDr.
split; first by rewrite addr_ge0.
move=> x y _ _; rewrite inner_metric_distanceE real_norm_metric_distanceE.
rewrite !add0r -scalerBr inner_normZ; apply: ler_wpM2r.
  exact: inner_norm_nonnegative.
by rewrite lerDl.
Qed.

(** Source for [integral_geometric_scaled_null]: if K is compact and
    I^m_1(K) = 0, then I^m_1(mu_r(K)) = 0: by 2.10.5, p. 173, almost
    every projection of K is L^m null, the projections of mu_r(K) have
    L^m measure |r|^m times those of K (3.2.26(2), p. 261), and
    mu_r(K) is compact, hence a Borel set.  Supporting the reduction by
    mu_eps in Federer 4.2.13, p. 410. *)
Lemma integral_geometric_scaled_null m (hmn : (m <= n)%N) (K : set X)
    (r : R) :
  @compact XT K -> @integral_geometric_measure R n m hmn 1 K = 0 ->
  @integral_geometric_measure R n m hmn 1
    ((fun x : E => (0 + r *: x : E)) @` K) = 0.
Proof.
move=> hK hK0.
have [B [hKB [_ hB]]] :=
  (integral_geometric_projection_null_iff hmn K (lexx 1%E)).1 hK0.
have hc : @compact E ((fun x : XT => (0 + r *: x : E)) @` K).
  apply: continuous_compact hK; apply: continuous_subspaceT.
  apply: metric_local_lipschitz_continuous_whole.
  exact: metric_lipschitz_is_local (integral_geometric_homothety_lipschitz r).
apply: (integral_geometric_projection_null_iff hmn _ (lexx 1%E)).2.
exists ((fun x : E => (0 + r *: x : E)) @` K); split=> //; split.
  exact: closed_borel_set (compact_closed (@metric_hausdorff R E) hc).
apply: (measure_almost_everywhere_mono (@theta_star_is_measure R n m hmn) _
  hB)=> p hp.
have hp' : projected_volume_function B p = 0 := hp.
change (projected_volume_function ((fun x : E => (0 + r *: x : E)) @` K) p
  = 0).
rewrite projected_volume_shift_scale.
have h0 : projected_volume_function K p = 0.
  apply/eqP; rewrite eq_le projected_volume_function_nonnegative andbT -hp'.
  exact: projected_volume_function_mono.
by rewrite h0 mule0.
Qed.

(** Source for [integral_geometric_rotation_choice]: Federer 4.2.13,
    p. 410: by 4.2.12, p. 409, applied to mu_(1/eps)(E), there is t in
    O(n) such that H^m(sigma_m[{a + eps^-1 t(e) : e in E} cap
    dmn sigma_m]) = 0 for L^n almost all a (Fubini, 2.6.2, p. 117, and
    theta_n(O(n)) = 1, 2.7.16, p. 139).  The rotation is returned as
    g = t and gi = t^-1. *)
Theorem integral_geometric_rotation_choice m (hmn : (m < n)%N) (K : set X)
    (eps : R) :
  (0 < m)%N -> @compact XT K ->
  @integral_geometric_measure R n m (ltnW hmn) 1 K = 0 ->
  exists g gi : Hom X X,
    [/\ forall x, NX (g x) = NX x, forall x, NX (gi x) = NX x,
      cancel g gi, cancel gi g &
      Leb [set a | @hausdorff_measure R E m (sigma m @` [set y |
        (exists2 e, K e & a + integral_geometric_chart g eps e = y) /\
        0 < u m y]) <> 0] = 0].
Proof.
move=> hm0 hK hK0.
have [mulO [invO [eO hO]]] := orthogonal_group_restriction_exists hBn hbn.
have [theta htheta] := orthogonal_normalised_haar_measure_exists hO.
have hK' := integral_geometric_scaled_null eps^-1 hK hK0.
have h12 := federer_4_2_12 hO htheta hm0 hK'.
set G := [set z | _] in h12.
have hsec := product_null_vertical_sections h12.
have [t ht] : exists t, Leb (product_vertical_section (~` G) t) = 0.
  apply: contrapT=> hno.
  have hall : ~` [set t | Leb (product_vertical_section (~` G) t) = 0] =
      setT.
    apply/seteqP; split=> [t //|t _ ht]; apply: hno; by exists t.
  move: hsec; rewrite /measure_almost_everywhere hall htheta.2=> /eqP.
  by rewrite eqe oner_eq0.
have [hK1 hK2] := orthogonal_element_inv hO t.
exists (om t), (om (invO t)); split=> //.
- exact: orthogonal_element_preserves_norm.
- exact: orthogonal_element_preserves_norm.
apply: (measure_null_subset (euclidean_lebesgue_is_measure R n) _ ht).
move=> a ha hGa; apply: ha.
apply: (measure_null_subset (@hausdorff_measure_is_measure R E m) _ hGa).
move=> _ [y [[e he hey] hy] <-].
exists y=> //; split=> //.
exists (0 + eps^-1 *: e); first by exists e.
change (om t (0 + eps^-1 *: e) + a = y).
rewrite -hey add0r integral_geometric_hom_scale.
by rewrite (integral_geometric_chartE (om t) eps) addrC.
Qed.
End IntegralGeometricDeformationRotation.
