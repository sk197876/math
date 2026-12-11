(** Giusti (2003), section 8.5 and Theorem 10.3, (10.11).
    The actual derivative of a unit cutoff vanishes on the
    open neighbourhood on which the cutoff is one. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric InnerNorm
  HilbertFormCompactness RealNormUP NormMetric Hom NormDifferentialUP NormClassOneUP
  NormDifferentialLocal NormDifferentialLinear NormDifferentialDirectional NormBoundedLinearTopology.
Import GRing.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section BoundaryCutoffPlateau.
Variables (R : realType) (m : nat).
Local Notation X := (R_n R m).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation NX := (inner_norm hX).
Local Notation GX := (inner_norm_real_norm hX).
Local Notation NS := (fun z : R^o => `|z|).
Local Notation GS := (@scalar_absolute_value_norm R).
Local Notation XT := (real_norm_metric_space GX).
Variables (eta : X -> R^o) (J : X -> Hom X R^o).
Variable W : set XT.

Lemma giusti_10_3_cutoff_plateau_differential_zero :
  is_norm_class_one_field NX NS setT eta J ->
  open W -> (forall x, W x -> eta x = 1) ->
  forall x, W x -> J x = 0.
Proof.
move=> hEta hW hOne x hx.
have hOpen : norm_domain_interior NX W x.
  exact: (@norm_domain_interior_neighbourhood R X NX GX W x).2 (open_nbhs_nbhs (conj hW hx)).
have hJ := @norm_class_one_differential R X R^o NX NS setT eta J hEta x Logic.I.
have hJD := @norm_differential_restrict R X R^o NX NS setT W eta x (J x)
  (fun _ _ => Logic.I) hOpen hJ.
have hConst := @norm_differential_domain_agreement R X R^o NX NS GX W eta
  (fun _ => 1) x (J x) hOne hJD.
apply: (@norm_differential_unique R X R^o NX NS GX GS W (fun _ => 1) x (J x) 0 hConst).
exact: (@norm_differential_constant R X R^o NX NS GX GS W x 1 hOpen).
Qed.
End BoundaryCutoffPlateau.
