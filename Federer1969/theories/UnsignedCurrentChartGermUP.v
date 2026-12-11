(** Federer (1969), 4.1.31(1), p.389:
    the shared local current chart in
    the proof of local rectifiability and
    boundary support. The source chart is
    literally unsigned; one constant integer sign
    selects the prescribed orientation near b.
    No existence is included in this definition. *)
From mathcomp Require Import all_boot all_order all_algebra
  classical_sets reals topology.
From Federer Require Import Hom RealNormUP NormMetric NormDifferentialUP InnerNorm
  HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct
  CurrentSpaces CurrentBoundary CurrentSupportGeometry UnsignedCurrentChartUP.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.
Section SignedUnsignedChartGerm.
Variable R : realType.
Hypothesis h2 : (1+1:R)!=0.
Variables n j : nat.
Local Notation X := (R_n R n).
Local Notation NX := (inner_norm (@euclidean_inner_productP R n)).
Local Notation hNX := (inner_norm_real_norm (@euclidean_inner_productP R n)).
Variable U : set X.
Hypothesis hU : forall x,U x->norm_domain_interior NX U x.
Local Notation C := (@current_space R h2 n U hU j.+1).
Local Notation DT := (@current_test_space R h2 n U hU j.+1).
Local Notation action := (@current_value R h2 n U hU j.+1).

(** Source for [is_signed_unsigned_current_chart_germ]:
    the local compact chart of the
    original proof. All-test agreement and
    separation from the actual chart boundary
    are explicit independent laws; local
    rectifiability and boundary locality will
    be deduced from this same witness.
    See Federer 4.1.31(1), p. 389. *)
Definition is_signed_unsigned_current_chart_germ (T : C) (b : X) : Prop :=
  exists W : set X,
    @open (real_norm_metric_space hNX) W /\ W b /\ W `<=` U /\
    exists s : R, exists P : C,
      (s= 1 \/ s= -1) /\
      @is_unsigned_current_chart R h2 n j.+1 U hU P /\
      (forall phi : DT,@current_test_support R h2 n j.+1 U hU phi `<=` W ->
        action T phi=s*action P phi) /\
      (forall x,W x ->
        ~@current_support R h2 n U hU j (@current_boundary R h2 n j U hU P) x).
End SignedUnsignedChartGerm.
