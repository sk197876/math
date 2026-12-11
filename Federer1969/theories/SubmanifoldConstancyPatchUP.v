(** Federer (1969), 4.1.31(2), pp.389–390:
    a local comparison triple consists of
    a connected relatively open manifold patch,
    a nonnegative multiplicity and one continuous
    unit orienting field. Its current comparison
    is made only on an actual ambient
    neighbourhood of that patch. Existence is
    separate from this independent specification. *)
From mathcomp Require Import all_boot all_order all_algebra
  classical_sets reals topology.
From Federer Require Import Hom RealNormUP NormMetric NormDifferentialUP
  InnerNorm HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct
  CurrentCoefficientNorms CurrentSpaces CurrentSupportGeometry
  SubmanifoldOrientationUP SubmanifoldOrientationCurrentUP.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.
Section SubmanifoldConstancyPatchSpecification.
Variable R : realType.
Hypothesis h2 : (1+1:R)!=0.
Variables n j : nat.
Local Notation m := j.+1.
Local Notation X := (R_n R n).
Local Notation NX := (inner_norm (@euclidean_inner_productP R n)).
Local Notation hNX := (inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation XT := (real_norm_metric_space hNX).
Variable U : set X.
Hypothesis hU : forall x,U x->norm_domain_interior NX U x.
Variable B : set X.
Variable T : @current_space R h2 n U hU m.
Variable b : X.
Variable Q : set X.
Variable p : R.
Local Notation QT := [the topologicalType of set_type (Q : set XT)].
Variable eta : QT->real_norm_metric_space (@current_vector_mass_real_norm R h2 n m).

(** Source for [is_submanifold_constancy_patch]: the
    local triples used in 4.1.31(2).
    The auxiliary current has the literal
    original Hausdorff action on Q, and
    comparison with T is restricted to
    original tests in W. No global
    integration representation of T or of
    an entire component is asserted.
    See Federer 4.1.31(2), pp. 389–390. *)
Record is_submanifold_constancy_patch : Prop := {
  (** Source for [submanifold_constancy_patch_point]:
      Federer 4.1.31(2), p. 390, first two paragraphs. Q is the local
      component containing b. *)
  submanifold_constancy_patch_point : Q b;
  (** Source for [submanifold_constancy_patch_subset]:
      Federer 4.1.31(2), p. 390, first two paragraphs. Take the local
      component within the submanifold B. *)
  submanifold_constancy_patch_subset : Q `<=` B;
  (** Source for [submanifold_constancy_patch_open]:
      Federer 4.1.31(2), p. 390, first two paragraphs. Each local
      component Q is relatively open in B. *)
  submanifold_constancy_patch_open : @open (subspace (B : set XT)) Q;
  (** Source for [submanifold_constancy_patch_connected]:
      Federer 4.1.31(2), p. 390, first two paragraphs. Use the connected
      component through b in the smaller coordinate neighbourhood. *)
  submanifold_constancy_patch_connected : @connected XT Q;
  (** Source for [submanifold_constancy_patch_nonnegative]:
      Federer 4.1.31(2), p. 390, first two paragraphs. Reversing the
      coordinate orientation if necessary gives a nonnegative local
      multiplicity. *)
  submanifold_constancy_patch_nonnegative : 0<=p;
  (** Source for [submanifold_constancy_patch_orientation]:
      Federer 4.1.31(2), p. 390, first two paragraphs. The local field
      orients Q. *)
  submanifold_constancy_patch_orientation :
    @is_submanifold_orienting_field R h2 n m Q eta;
  (** Source for [submanifold_constancy_patch_test_germ]:
      Federer 4.1.31(2), p. 390, first two paragraphs. The support
      exclusion means that tests supported in a sufficiently small
      neighbourhood of b give the same action for the original current
      and the stated multiple of the oriented integral. *)
  submanifold_constancy_patch_test_germ :
    exists W : set X,
      @open XT W /\ W b /\ W `<=` U /\ B `&` W=Q /\
      exists P : @current_space R h2 n U hU m,
        @is_submanifold_orientation_current R h2 n m U hU Q eta P /\
        forall phi : @current_test_space R h2 n U hU m,
          @current_test_support R h2 n m U hU phi `<=` W ->
          @current_value R h2 n U hU m T phi=
            p*@current_value R h2 n U hU m P phi
}.
End SubmanifoldConstancyPatchSpecification.
