(** Federer (1969), 4.2.11, printed pp. 408–409: the Fubini argument of the
    proof. Let A be a Borel subset of R^n with I^m_1(A) = 0, 0 < m < n, and
    p in O*(n,m+1). The (n-m)-planes through the (n-m-1)-plane
    s(p^{-1}{y}) are the planes s(p^{-1}(y + R g(v))), v in R^m, where g is
    the chart of ProjectionNullImageChart.v. For (theta_n x L^(m+1)) almost
    all (s,y), the set of v for which this plane meets A is L^m null.
    The joint set is measurable by the Suslin argument of 2.10.16
    (projection_joint_precomposition_measurable). For fixed v its section
    is null by 2.10.16 applied to q(v) o p in O*(n,m) and by
    euclidean_epimorphism_preimage_null; Fubini 2.6.2 concludes. Federer
    performs the same computation over G x S; the chart replaces the
    sphere S of directions. *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets
  reals constructive_ereal topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct
  InnerMetric
  FiniteCoordinates EuclideanProjectionSpace EuclideanProjectionMetric
  EuclideanProjectionComposition EuclideanOrthogonalInvariantMeasures
  OrthogonalInjectionSpaces OrthogonalGroupTopology IsotropyGroupTopology
  LinearGroupTopology LinearGroupSealed HomogeneousSpaceUP HomogeneousSpaceLaws
  CompactGroupHaarNormalisation AffineSubspaceSpace
    AffineSubspaceInvariantMeasure
  ProjectionJointMultiplicity ProjectionMultiplicityPrecomposition
  IntegralGeometricMeasure EuclideanLebesgueDimensions EuclideanLebesgueHaar
  EuclideanEpimorphismNull PartialFunctionBasic PartialFunctionUP MeasureUP
  MeasureBasic MeasureAlmostUP MeasureAlmostBasic MeasurableFunctionUP
  MeasureIntegralUP MeasureIntegralUniqueness MeasureConullZeroIntegral
  ProductMeasure ProductSections ProductSetFubini ProductNullSections
  CountablyMeasurableUP CountablyMeasurableBasic CountablyMeasurableProduct
  CountablyMeasurableSubsets CountableBorelProduct CountableOpenBaseUP
  BorelRegularMeasureUP RadonMeasureUP RadonBorelRegularity TopologicalBorel
  TopologicalProductMaps ExtendedRealOrderTopology CountableOrderIntervals
    CountingMeasure
  CountingInjectionBound MappingMultiplicity
  OrthogonalHaarRegularity MeasureSplit Hom
  ProjectionNullImageChart ProjectionNullImageParameter.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.
Local Open Scope ereal_scope.

(** Source for [projection_hit_measurable]: "S is a Suslin set" and hence
    measurable, Federer 4.2.11, p. 409, with 2.2.12: the set of x for which
    the fibre of (u x).2 over (u x).1 meets A is measurable when u is
    continuous and A is a Borel set. *)
Lemma projection_hit_measurable (R : realType) (X : topologicalType)
    (n m : nat) (mu : set X -> \bar R)
    (u : X -> inner_metric_space (@euclidean_inner_productP R m) *
      orthogonal_projection_metric_space R n m)
    (A : set (inner_metric_space (@euclidean_inner_productP R n))) :
  is_measure mu -> (forall C, closed C -> measure_measurable mu C) ->
  continuous u -> borel_set A ->
  measure_measurable mu
    [set x | exists a, A a /\ euclidean_projection_linear (u x).2 a = (u x).1].
Proof.
move=> hm hclosed hu hA.
have hf := projection_joint_precomposition_measurable hm hclosed hu hA.
have hhalf : (0 < 2^-1 :> R)%R by rewrite invr_gt0 ltr0n.
have hO := measurable_function_open_preimage hf
  (order_strict_upper_ray_open ((2^-1)%:E : extended_real_line R)).
suff -> : [set x | exists a, A a /\ euclidean_projection_linear (u x).2 a =
    (u x).1] = partial_function_preimage (partial_function_total
      (fun x => projection_joint_multiplicity A (u x)))
    [set y | (2^-1)%:E < y] by [].
apply/seteqP; split=> x.
  move=> [a [hAa ha]].
  exists (projection_joint_multiplicity A (u x)); split=> //=.
  have h1 : 1 <= projection_joint_multiplicity A (u x).
    rewrite /projection_joint_multiplicity /mapping_multiplicity.
    rewrite -(counting_measure_singleton_value R a).
    by apply: (measure_mono (counting_measure_is_measure R _))=> w ->.
  apply: (lt_le_trans _ h1).
  by rewrite lte_fin invf_lt1 ?ltr0n // ltr1n.
move=> [y [hy hyc]]; rewrite /= in hy; subst y.
apply: contrapT=> hne.
have he : mapping_fibre (euclidean_projection_linear (u x).2) A (u x).1 = set0.
  apply/seteqP; split=> // a [hAa ha]; apply: hne; by exists a.
move: hyc; rewrite /projection_joint_multiplicity /mapping_multiplicity he.
rewrite (measure_empty (counting_measure_is_measure R _))=> hlt.
have h0 : (0 : \bar R) <= (2^-1)%:E by rewrite lee_fin invr_ge0 ler0n.
by have := lt_le_trans hlt h0; rewrite ltxx.
Qed.

(** Source for [measurable_product_null_vertical]: Fubini's theorem 2.6.2,
    p. 115, for null sets: a countably measurable set whose vertical sections
    are almost all null is null, supporting Federer 4.2.11, p. 409. *)
Lemma measurable_product_null_vertical (R : realType) (X Y : choiceType)
    (alpha : set X -> \bar R) (beta : set Y -> \bar R)
    (ha : is_measure alpha) (hb : is_measure beta) (S : set (X * Y)) :
  measure_countably_measurable (product_measure ha hb) S ->
  measure_almost_everywhere alpha
    [set x | beta (product_vertical_section S x) = 0] ->
  product_measure ha hb S = 0.
Proof.
move=> hS hae.
have [_ [_ [hi _]]] := product_set_fubini hS.
have hz : is_measure_integral alpha (partial_function_total
    (fun x => beta (product_vertical_section S x))) 0.
  exact: (measure_almost_zero_integral ha).
exact: (measure_integral_unique hi hz).
Qed.

(** Source for [measurable_product_null_horizontal]: the same with
    horizontal sections, Federer 2.6.2, p. 115, supporting 4.2.11,
    p. 409. *)
Lemma measurable_product_null_horizontal (R : realType) (X Y : choiceType)
    (alpha : set X -> \bar R) (beta : set Y -> \bar R)
    (ha : is_measure alpha) (hb : is_measure beta) (S : set (X * Y)) :
  measure_countably_measurable (product_measure ha hb) S ->
  measure_almost_everywhere beta
    [set y | alpha (product_horizontal_section S y) = 0] ->
  product_measure ha hb S = 0.
Proof.
move=> hS hae.
have [_ [_ [_ hi]]] := product_set_fubini hS.
have hz : is_measure_integral beta (partial_function_total
    (fun y => alpha (product_horizontal_section S y))) 0.
  exact: (measure_almost_zero_integral hb).
exact: (measure_integral_unique hi hz).
Qed.

Section ChartFubini.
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
Variable m : nat.
Local Notation E1 := (inner_metric_space (@euclidean_inner_productP R m.+1)).
Local Notation VT := (inner_metric_space (@euclidean_inner_productP R m)).
Local Notation P1 := (orthogonal_projection_metric_space R n m.+1).
Local Notation Pm := (orthogonal_projection_metric_space R n m).
Local Notation Ap1 := (orthogonal_projection_action
  (@euclidean_inner_productP R m.+1) hBn hbn hO).
Local Notation Apm := (orthogonal_projection_action
  (@euclidean_inner_productP R m) hBn hbn hO).
Variable p : P1.
Local Notation q := (orbit_map Ap1 p).
Local Notation hL1 := (@euclidean_lebesgue_is_measure R m.+1).
Local Notation hLm := (@euclidean_lebesgue_is_measure R m).
Local Notation PE := (product_measure hth hL1).
Let hPE : is_measure PE := product_measure_is_measure hth hL1.
Local Notation PM := (product_measure hPE hLm).

(** Source for [chart_parameter_hit]: the set of ((s,y),v) for which the
    (n-m)-plane s(p^{-1}(y + R g(v))) meets A, supporting Federer 4.2.11,
    p. 409. *)
Definition chart_parameter_hit (A : set En) : set ((O * E1) * VT) :=
  [set z | exists x, A x /\ chart_projection_fun z.2
    (euclidean_projection_linear (q z.1.1) x) = chart_projection_fun z.2 z.1.2].

Lemma chart_theta_whole : measure_countably_measurable theta setT.
Proof.
apply: finite_measurable_set_countably_measurable.
  exact: measure_measurable_whole.
by rewrite htheta.2 ltry.
Qed.

Lemma chart_parameter_background :
  (exists W : nat -> set (O * E1), is_countable_open_base W) /\
  is_borel_regular_measure PE /\ measure_countably_measurable PE setT.
Proof.
exact: (countable_borel_product_background hth hL1
  (orthogonal_group_countable_base R n) (euclidean_countable_open_base R m.+1)
  (orthogonal_normalised_haar_borel_regular hO htheta)
  (euclidean_lebesgue_borel_regular R m.+1) chart_theta_whole
  (euclidean_lebesgue_countably_measurable R m.+1)).
Qed.

Lemma chart_joint_background :
  is_borel_regular_measure PM /\ measure_countably_measurable PM setT.
Proof.
have [hW [hr hw]] := chart_parameter_background.
have [_ [hr' hw']] := countable_borel_product_background hPE hLm hW
  (euclidean_countable_open_base R m) hr (euclidean_lebesgue_borel_regular R m)
  hw (euclidean_lebesgue_countably_measurable R m).
by split.
Qed.
Lemma chart_projection_onto v (y : R_n R m) :
  chart_projection_fun v (chart_coprojection_fun v y) = y.
Proof.
by rewrite /chart_projection_fun /chart_coprojection_fun chart_reflectionK
  chart_drop_extend.
Qed.

(** Source for [chart_orbit_composition]: the orbit point of q(v) o p at s
    is q(v) o (p o s^{-1}), supporting Federer 4.2.11, p. 409. *)
Lemma chart_orbit_composition
    (C : orthogonal_projection_metric_space R m.+1 m * P1 -> Pm) :
  is_euclidean_projection_composition C -> forall v s x,
  euclidean_projection_linear (orbit_map Apm (C (chart_projection v, p)) s) x =
  chart_projection_fun v (euclidean_projection_linear (q s) x).
Proof.
move=> hC v s x.
rewrite /orbit_map /euclidean_projection_linear !hom_as_linearE.
rewrite !orthogonal_projection_actionE.
exact: hC.
Qed.
Lemma chart_parameter_closed (C : set (O * E1)) :
  closed C -> measure_measurable PE C.
Proof.
have [_ [hr _]] := chart_parameter_background.
by move=> hC; exact: (borel_regular_borel_measurable hPE hr (closed_borel_set
  hC)).
Qed.

Lemma chart_orbit_continuous : continuous (q : O -> P1).
Proof.
exact: (orbit_map_continuous (orthogonal_projections_homogeneous
  (@euclidean_inner_productP R m.+1) (@coordinate_basisP R m.+1) hO) p).
Qed.

Lemma chart_orbit_fst_continuous : continuous (fun z : O * E1 => (q z.1 : P1)).
Proof.
move=> z.
have h1 := @first_projection_continuous O E1 z.
have h2 := @chart_orbit_continuous z.1.
exact: (continuous_comp h1 h2).
Qed.

(** Source for [chart_parameter_section_null]: for fixed v the set of
    (s,y) for which s(p^{-1}(y + R g(v))) meets A is null, by 2.10.16 for
    q(v) o p in O*(n,m), Federer 4.2.11, p. 409. *)
Lemma chart_parameter_section_null (hmn : (m <= n)%N) (A : set En) :
  (0 < m)%N -> borel_set A -> @integral_geometric_measure R n m hmn 1 A = 0 ->
  forall v, PE (product_horizontal_section (chart_parameter_hit A) v) = 0.
Proof.
move=> hm0 hA hI v.
have [C hC] := @euclidean_projection_composition_exists R n m.+1 m.
have hCc := euclidean_projection_composition_continuous hC.
pose p' := C (chart_projection v, p).
have hH := @projection_parameter_null R n mulO invO eO hO theta htheta hth m hmn
  p' A hm0 hA hI.
have hHv := product_null_vertical_sections hH.
have [_ [_ hwh]] := chart_parameter_background.
pose u (z : O * E1) : VT * Pm :=
  ((chart_projection_fun v z.2 : VT), C (chart_projection v, q z.1)).
have hSe : product_horizontal_section (chart_parameter_hit A) v =
    [set z | exists a, A a /\ euclidean_projection_linear (u z).2 a = (u z).1].
  apply/seteqP; split=> z [a [hAa ha]]; exists a; split=> //.
    by rewrite /= hC chart_projectionE.
  by move: ha; rewrite /= hC chart_projectionE.
have hu : continuous u.
  apply: topological_pair_continuous.
    pose w := fun z : O * E1 =>
      ((chart_projection v : euclidean_projection_space R m.+1 m), z.2).
    have hw : continuous w.
      apply: topological_pair_continuous; last exact:
        second_projection_continuous.
      by move=> z; exact: cst_continuous.
    have hf1 : continuous ((fun z0 : euclidean_projection_space R m.+1 m * E1 =>
        (euclidean_projection_linear z0.1 z0.2 : VT)) \o w).
      move=> z.
      exact: (@continuous_comp (O * E1)%type
        (euclidean_projection_space R m.+1 m * E1)%type VT w
        (fun z0 => (euclidean_projection_linear z0.1 z0.2 : VT)) z (hw z)
        (@euclidean_projection_evaluation_continuous R m.+1 m (w z))).
    exact: hf1.
  pose w := fun z : O * E1 =>
    ((chart_projection v : orthogonal_projection_metric_space R m.+1 m),
      (q z.1 : P1)).
  have hw : continuous w.
    apply: topological_pair_continuous; first by move=> z; exact:
      cst_continuous.
    move=> z; exact: (@continuous_comp (O * E1)%type O P1 fst q z
      (@first_projection_continuous O E1 z) (@chart_orbit_continuous z.1)).
  move=> z; exact: (continuous_comp (hw z) (hCc (w z))).
have hSm : measure_measurable PE
    (product_horizontal_section (chart_parameter_hit A) v).
  rewrite hSe; exact: (projection_hit_measurable hPE chart_parameter_closed hu
    hA).
have hSc := measurable_subset_countably_measurable hPE hSm (@subsetT _ _) hwh.
apply: (measurable_product_null_vertical hSc).
apply: (measure_almost_everywhere_mono hth _ hHv)=> s hs.
apply: (measure_null_subset hL1 _ (euclidean_epimorphism_preimage_null
  (p := euclidean_projection_linear (chart_projection v)) _ hs)).
  move=> y [x [hAx hx]]; exists x; split=> //.
  by rewrite (chart_orbit_composition hC) chart_projectionE.
move=> y; exists (chart_coprojection_fun v y).
by rewrite chart_projectionE chart_projection_onto.
Qed.
(** Source for [chart_parameter_joint_null]: "for (theta_n x L^(m+1))
    almost all (s,y), L^m almost no (n-m)-plane through s(p^{-1}{y})
    meets A", the Fubini step of Federer 4.2.11, p. 409, by 2.6.2. *)
Theorem chart_parameter_joint_null (hmn : (m <= n)%N) (A : set En) :
  (0 < m)%N -> borel_set A -> @integral_geometric_measure R n m hmn 1 A = 0 ->
  measure_almost_everywhere PE
    [set z | euclidean_lebesgue_measure m
      (product_vertical_section (chart_parameter_hit A) z) = 0].
Proof.
move=> hm0 hA hI.
have [C hC] := @euclidean_projection_composition_exists R n m.+1 m.
have hCc := euclidean_projection_composition_continuous hC.
have hPM : is_measure PM := product_measure_is_measure hPE hLm.
have [hr hw] := chart_joint_background.
pose u (z : (O * E1) * VT) : VT * Pm :=
  ((chart_projection_fun z.2 z.1.2 : VT), C (chart_projection z.2, q z.1.1)).
have hBe : chart_parameter_hit A =
    [set z | exists a, A a /\ euclidean_projection_linear (u z).2 a = (u z).1].
  apply/seteqP; split=> z [a [hAa ha]]; exists a; split=> //.
    by rewrite /= hC chart_projectionE.
  by move: ha; rewrite /= hC chart_projectionE.
have hch : continuous
    (@chart_projection R m : VT -> euclidean_projection_space R m.+1 m).
  exact: chart_projection_continuous.
have hchm : continuous
    (@chart_projection R m : VT -> orthogonal_projection_metric_space R m.+1 m).
  exact: chart_projection_continuous.
have hu : continuous u.
  apply: topological_pair_continuous.
    pose w := fun z : (O * E1) * VT =>
      ((chart_projection z.2 : euclidean_projection_space R m.+1 m), z.1.2).
    have hw2 : continuous w.
      apply: topological_pair_continuous.
        move=> z; exact: (@continuous_comp ((O * E1) * VT)%type VT
          (euclidean_projection_space R m.+1 m) snd (@chart_projection R m) z
          (@second_projection_continuous (O * E1)%type VT z) (hch z.2)).
      move=> z; exact: (@continuous_comp ((O * E1) * VT)%type (O * E1)%type E1
        fst snd z (@first_projection_continuous (O * E1)%type VT z)
        (@second_projection_continuous O E1 z.1)).
    have hf1 : continuous ((fun z0 : euclidean_projection_space R m.+1 m * E1 =>
        (euclidean_projection_linear z0.1 z0.2 : VT)) \o w).
      move=> z.
      exact: (@continuous_comp ((O * E1) * VT)%type
        (euclidean_projection_space R m.+1 m * E1)%type VT w
        (fun z0 => (euclidean_projection_linear z0.1 z0.2 : VT)) z (hw2 z)
        (@euclidean_projection_evaluation_continuous R m.+1 m (w z))).
    exact: hf1.
  pose w := fun z : (O * E1) * VT =>
    ((chart_projection z.2 : orthogonal_projection_metric_space R m.+1 m),
      (q z.1.1 : P1)).
  have hw2 : continuous w.
    apply: topological_pair_continuous.
      move=> z; exact: (@continuous_comp ((O * E1) * VT)%type VT
        (orthogonal_projection_metric_space R m.+1 m) snd (@chart_projection R
          m)
        z (@second_projection_continuous (O * E1)%type VT z) (hchm z.2)).
    move=> z; exact: (@continuous_comp ((O * E1) * VT)%type (O * E1)%type P1
      fst (fun z0 : O * E1 => (q z0.1 : P1)) z
      (@first_projection_continuous (O * E1)%type VT z)
      (@chart_orbit_fst_continuous z.1)).
  move=> z; exact: (continuous_comp (hw2 z) (hCc (w z))).
have hclosed (D : set ((O * E1) * VT)) : closed D -> measure_measurable PM D.
  by move=> hD; exact: (borel_regular_borel_measurable hPM hr
    (closed_borel_set hD)).
have hBm : measure_measurable PM (chart_parameter_hit A).
  rewrite hBe; exact: (projection_hit_measurable hPM hclosed hu hA).
have hBc := measurable_subset_countably_measurable hPM hBm (@subsetT _ _) hw.
have hnull : PM (chart_parameter_hit A) = 0.
  apply: (measurable_product_null_horizontal hBc).
  apply: (measure_almost_everywhere_mono hLm _
    (measure_almost_everywhere_true hLm))=> v _.
  exact: (@chart_parameter_section_null hmn A hm0 hA hI v).
exact: (product_null_vertical_sections hnull).
Qed.
End ChartFubini.
