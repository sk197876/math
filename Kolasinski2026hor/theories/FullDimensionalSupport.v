(** MK2, Theorem 10.8, the full-dimensional case. The weight
    is a nonnegative constant multiple of Lebesgue measure
    locally on each component, after the distributional
    constancy step. The support in the open domain is then
    open and itself gives the smooth cover. *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets cardinality
  reals constructive_ereal ereal topology.
From Federer Require Import TensorUP Hom GrassmannAbbreviations EuclideanInnerProduct InnerMetric
  InnerNorm HilbertFormCompactness NormMetric InnerNormTopologyAdapters RealNormUP NormDifferentialUP
  NormRegularity NormRegularityOperations NormBoundedLinearTopology NormDiffeomorphismUP
  GrassmannSubspaces ModuleQuotient FiniteCoordinates NonzeroSimple AssociatedSubspace SimpleElementary
  ExteriorGrading ExteriorDeterminant FiniteExteriorPowers StandardEuclideanOrientation EuclideanLinearMaps
  EuclideanSubmanifoldUP FiniteInnerSmoothSubmanifoldUP
  MeasureUP MeasureBasic MeasureSupportUP MeasureSupport MeasureAlmostUP
  EuclideanLebesgueDimensions EuclideanOpenPositiveMass HausdorffMeasure.
From MK2 Require Import SupportRectifiability.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section FullDimensionalSupport.
Variables (R : realType) (n : nat).
Local Notation E := (R_n R n).
Local Notation IP := (@euclidean_inner_productP R n).
Local Notation X := (inner_metric_space IP).
Local Notation N := (inner_norm IP).
Local Notation hN := (inner_norm_real_norm IP).
Local Notation XN := (real_norm_metric_space hN).
Local Notation L := (@euclidean_lebesgue_measure R n).

Lemma mk2_10_8_full_support_open (U : set X) (mu : set X -> \bar R) :
  is_measure mu ->
  (forall a, U a -> exists (G : set X) (c : R),
    [ /\ open G, G a, G `<=` U, 0 <= c &
      forall A, A `<=` G -> mu A = (c%:E * L A)%E ]) ->
  open (measure_support mu `&` U).
Proof.
move=> is_mu locally_constant.
rewrite openE=> a [support_a Ua].
have [G [c [open_G Ga G_U c0 agrees]]] := locally_constant a Ua.
have support := measure_support_neighborhood_law (measure_support_specification mu).
have c_positive : 0 < c.
  rewrite lt_neqAle eq_sym c0 andbT; apply/eqP=> c_zero.
  apply: ((support a).1 support_a G open_G Ga).
  by rewrite agrees // c_zero mul0e.
apply: (filterS _ (open_nbhs_nbhs (conj open_G Ga)))=> x Gx; split; last exact: G_U.
apply: (support x).2=> O open_O Ox null_O.
have Lpositive := @euclidean_open_positive_mass R n (O `&` G) x (openI open_O open_G) (conj Ox Gx).
have positive : (0 < mu (O `&` G))%E.
  have OG_G : O `&` G `<=` G := fun _ h => h.2.
  rewrite (agrees _ OG_G); apply: mule_gt0 Lpositive.
  by rewrite lte_fin.
have OG_O : O `&` G `<=` O := fun _ h => h.1.
have upper := measure_mono is_mu OG_O.
by rewrite null_O in upper; move: (lt_le_trans positive upper); rewrite ltxx.
Qed.

Lemma mk2_10_8_open_full_smooth (A : set X) :
  open A -> @is_euclidean_smooth_submanifold R n n A.
Proof.
move=> open_A a Aa.
have open_norm : @open XN A := (inner_norm_openP IP A).1 open_A.
have interior x : A x -> norm_domain_interior N A x.
  by move=> Ax; apply: (norm_domain_interior_neighbourhood hN A x).2;
    exact: open_nbhs_nbhs (conj open_norm Ax).
pose b := @coordinate_basis R n.
pose h2 := euclidean_two_nonzero R.
pose v := top_vector b.
have v_simple : simple v := @product_simple R E n b.
have v_nonzero := @top_vector_nonzero R h2 n E b (@coordinate_basisP R n).
pose xi := @nonzero_simple_lift R E n v v_nonzero v_simple.
pose Z := associated_G h2 xi.
have plane x : grassmann_val Z x.
  apply/(associated_GE h2 xi).
  change (([set y : E | FedererSimple.T (e_lambda b (ord_tuple n)) y]) x).
  by rewrite standard_euclidean_orientation_plane.
pose Id := hom_of_linear (linear_id E).
have bounded : norm_bounded_linear N N Id.
  by exists 1; split; [exact: ler01 | move=> x; rewrite hom_of_linearE mul1r].
have same : forall x : E, Id x = x by move=> x; exact: hom_of_linearE.
exists A, A, id, id, Z=> k; constructor; first exact: interior.
- have regular := @norm_class_linear R E E N N hN hN A Id k interior bounded.
  have identity_class := @norm_class_domain_agreement R E E N N hN hN A Id id k
    (fun x _ => same x) regular.
  constructor=> //.
  exists Id, Id; split; first exact: bounded.
  by split; first exact: bounded; split=> x; rewrite !same.
- apply/seteqP; split=> x.
  + move=> [y [Ay _] <-]; split; [exact: plane | exact: Ay].
  + by move=> [_ Ax]; exists x; [split |].
Qed.

Theorem mk2_10_8_full_dimensional_cover_of_locally_constant_weight (U : set X) (mu : set X -> \bar R) :
  is_measure mu ->
  (forall a, U a -> exists (G : set X) (c : R),
    [ /\ open G, G a, G `<=` U, 0 <= c &
      forall A, A `<=` G -> mu A = (c%:E * L A)%E ]) ->
  @mk2_has_countable_manifold_cover R n n (@is_euclidean_smooth_submanifold R n n) (measure_support mu `&` U).
Proof.
move=> is_mu component_weights.
pose S := measure_support mu `&` U.
have smooth := mk2_10_8_open_full_smooth (mk2_10_8_full_support_open is_mu component_weights).
exists [set S]; split; first exact: finite_set_countable (finite_set1 S).
split; first by move=> A ->.
have union_S : (\bigcup_(A in [set S]) A) = S.
  apply/seteqP; split=> x; first by move=> [A ->].
  by move=> Sx; exists S.
by rewrite /measure_almost_included union_S setDv (measure_empty (@hausdorff_measure_is_measure R X n)).
Qed.

End FullDimensionalSupport.
