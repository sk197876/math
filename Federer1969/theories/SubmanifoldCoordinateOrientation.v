(** Federer (1969), 4.1.31, pp.389–390:
    the normalized actual inverse differential
    orients every ambient open coordinate
    subpatch. Its continuity is in the
    actual finite-dimensional current coefficient topology;
    no global orientation is assumed. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  functions classical_sets reals topology.
From Federer Require Import ModuleQuotient Hom RealNormUP NormMetric NormDifferentialUP
  NormClassOneUP NormClassZeroTopology NormRegularity NormOpenTopology
  NormCoordinateSystemUP MetricSubsetBackground InnerNorm HilbertFormCompactness
  GrassmannAbbreviations EuclideanInnerProduct EuclideanLinearMaps ExteriorGrading ExteriorNorm
  CurrentCoefficientNorms EuclideanDifferentialOrientationContinuity
  EuclideanClassOneOrientationContinuity TangentConeUP TangentConeLocal
  SubmanifoldOrientationUP
  EuclideanDifferentialOrientation NormBoundedLinearTopology IsotropyGroupTopology.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

(** Source for [submanifold_coordinate_orientation]: the
    original normalized differential orientation at
    phi(x), on the literal retained patch.
    This is a direct expression in
    the supplied differential field, with no
    selected value outside its valid domain.
    See Federer 4.1.31, pp. 389–390. *)
Definition submanifold_coordinate_orientation (R : realType) (h2 : (1+1:R)!=0) n m
    (Q : set (R_n R n)) (phi : R_n R n->R_n R m)
    (D : R_n R m->Hom (R_n R m) (R_n R n))
    (q : set_type (Q : set (real_norm_metric_space
      (inner_norm_real_norm (@euclidean_inner_productP R n))))) :
    real_norm_metric_space (@current_vector_mass_real_norm R h2 n m) :=
  euclidean_differential_orientation (D (phi (set_val q))).

Section CoordinateOrientationLaws.
Variable R : realType.
Hypothesis h2 : (1+1:R)!=0.
Variables n m : nat.
Local Notation X := (R_n R n).
Local Notation S := (R_n R m).
Local Notation NX := (inner_norm (@euclidean_inner_productP R n)).
Local Notation NS := (inner_norm (@euclidean_inner_productP R m)).
Local Notation hNX := (inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation hNS := (inner_norm_real_norm (@euclidean_inner_productP R m)).
Local Notation XT := (real_norm_metric_space hNX).
Local Notation ST := (real_norm_metric_space hNS).
Variables B T0 : set X.
Variables V0 : set S.
Variables (phi : X->S) (psi : S->X).
Hypothesis hCoordinate : is_norm_coordinate_system hNX hNS B T0 V0 phi psi 1%N.
Variable D : S->Hom S X.
Hypothesis hD : is_norm_class_one_field NS NX V0 psi D.
Hypothesis hInjective : forall u,V0 u->injective (D u).
Hypothesis hRange : forall u,V0 u->norm_tangent_cone NX B (psi u)=range (D u).
Variable W : set X.
Hypothesis hW : @open XT W.
Hypothesis hWT0 : W `<=` T0.
Local Notation Q := (B `&` W).
Local Notation QT := [the topologicalType of set_type (Q : set XT)].
Local Notation T0T := (metric_subset (T0 : set XT)).
Local Notation V0T := (metric_subset (V0 : set ST)).
Local Notation eta := (@submanifold_coordinate_orientation R h2 n m Q phi D).

(** Source for [submanifold_coordinate_orientation_laws]:
    the local orienting field used in
    both clauses of 4.1.31. Unit length,
    simplicity and the actual tangent plane
    follow from the injective coordinate differential;
    its continuity is proved before selection
    of any multiplicity.
    See Federer 4.1.31, pp. 389–390. *)
Theorem submanifold_coordinate_orientation_laws :
  @is_submanifold_orienting_field R h2 n m Q eta.
Proof.
pose liftT (q : QT) : T0T :=
  exist _ (set_val q) (mem_set (@hWT0 (set_val q) (set_valP q).2)).
have hLiftT : continuous liftT.
  apply: ((@continuousP QT T0T liftT).2)=> A [O hO <-].
  change (@open QT (set_val @^-1` O)).
  exact: ((@continuousP QT XT set_val).1 (@set_type_val_continuous XT Q) O hO).
have hPhi := @norm_class_zero_restriction_continuous R X S NX NS hNX hNS T0 phi
  (norm_class_continuous (norm_coordinate_class_forward hCoordinate)).
have hPhiQ : continuous (fun q : QT=>(phi (set_val q) : ST)).
  move=> q; exact: continuous_comp (hLiftT q) (hPhi (liftT q)).
pose liftV (q : QT) : V0T := exist _ (phi (set_val q)) (mem_set
  (norm_coordinate_forward_range hCoordinate (@hWT0 (set_val q) (set_valP q).2))).
have hLiftV : continuous liftV.
  apply: ((@continuousP QT V0T liftV).2)=> A [O hO <-].
  change (@open QT ((fun q : QT=>phi (set_val q)) @^-1` O)).
  exact: ((@continuousP QT ST (fun q : QT=>phi (set_val q))).1 hPhiQ O hO).
have hEta := @euclidean_class_one_orientation_continuous R h2 m n V0 psi D hD hInjective.
have hParameter (q : QT) : V0 (phi (set_val q)) :=
  norm_coordinate_forward_range hCoordinate (@hWT0 (set_val q) (set_valP q).2).
constructor.
- move=> q; exact: continuous_comp (hLiftV q) (hEta (liftV q)).
- move=> q; exact: (euclidean_differential_orientation_unit_simple
    (@hInjective (phi (set_val q)) (hParameter q))).1.
- move=> q.
  change (@exterior_norm R h2 X (@euclidean_inner_product R n)
    (@euclidean_inner_productP R n) m (euclidean_differential_orientation (D (phi (set_val q))))= 1).
  have hEvidence : h2=euclidean_two_nonzero R := Prop_irrelevance _ _.
  rewrite hEvidence.
  exact: (euclidean_differential_orientation_unit_simple
    (@hInjective (phi (set_val q)) (hParameter q))).2.
- move=> q.
  have hInterior : norm_domain_interior NX W (set_val q).
    apply: (@norm_domain_interior_neighbourhood R X NX hNX W (set_val q)).2.
    exact: open_nbhs_nbhs (conj hW (set_valP q).2).
  rewrite (@norm_tangent_open_restriction R X NX B W (set_val q) hInterior).
  have hOriginal := @hRange (phi (set_val q)) (hParameter q).
  rewrite (@norm_coordinate_base_inverse R X S NX NS hNX hNS B T0 V0 phi psi
    1%N hCoordinate (set_val q) (set_valP q).1 (@hWT0 (set_val q) (set_valP q).2))
    in hOriginal.
  exact: eq_trans hOriginal (esym (euclidean_differential_orientation_associated
    (@hInjective (phi (set_val q)) (hParameter q)))).
Qed.
End CoordinateOrientationLaws.
