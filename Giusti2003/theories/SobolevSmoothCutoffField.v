(** Giusti (2003), Theorem 3.10, pp. 96–97. Multiplication by
    a smooth cutoff supported inside the open patch gives a
    compactly supported class-one function on the whole space. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric InnerNorm InnerNormedTopology InnerNormTopologyAdapters
  HilbertFormCompactness RealNormUP NormMetric Hom NormDifferentialUP NormDifferentialDirectional NormClassOneUP NormOpenDomainLaws NormBoundedLinearTopology
  NormRegularity NormRegularityLocal NormRegularityOperations NormRegularityBilinear
  NormClassOneRestriction NormClassZeroTopology NormDifferentialLocalAgreement NormDifferentialLinear NormDifferentialLocal
  NormedSegmentBounded NormHigherCurveDerivativeUP.
From Giusti2003 Require Import DifferenceQuotientCutoffEnergy.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section SobolevSmoothCutoffField.
Variables (R : realType) (m : nat).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation X := (R_n R m).
Local Notation E := (inner_metric_space hX).
Local Notation NX := (inner_norm hX).
Local Notation GX := (inner_norm_real_norm hX).
Local Notation XT := (real_norm_metric_space GX).
Local Notation NS := (fun z : R^o => `|z|).
Local Notation GS := (@scalar_absolute_value_norm R).
Local Notation C1 U f F := (is_norm_class_one_field NX NS U f F).
Variables (U : set X) (K : set E).
Hypotheses (hU : forall x, U x -> norm_domain_interior NX U x)
  (hK : compact K) (hKU : K `<=` U).
Variables (eta f : X -> R^o) (J F : X -> Hom X R^o).
Hypotheses (hEta : C1 setT eta J) (hF : C1 U f F)
  (hOff : forall x, ~ K x -> eta x=0 /\ J x=0).
Local Notation v := (fun x : X => (eta x*f x : R^o)).
Local Notation V := (fun x : X => eta x*:F x+f x*:J x).

Theorem giusti_3_10_cutoff_class_one :
  C1 setT v V /\ (forall x, ~ K x -> v x=0 /\ V x=0).
Proof.
have hOffV x : ~ K x -> v x=0 /\ V x=0.
  move=> hx; have [h0 h1] := @hOff x hx.
  by rewrite h0 h1 mul0r scale0r scaler0 addr0.
have hEtaU := @norm_class_one_field_open_restriction R X R^o NX NS setT U eta J
  (fun _ _ => Logic.I) hU hEta.
have hE := (@norm_class_firstP R X R^o NX NS GX GS U eta).2 (ex_intro _ _ hEtaU).
have hW := (@norm_class_firstP R X R^o NX NS GX GS U f).2 (ex_intro _ _ hF).
have hC := @norm_class_scalar_product R X R^o NX NS GX GS U eta f 1%N hE hW.
change (norm_class GX GS U v 1%N) in hC.
have hClass : norm_class GX GS setT v 1%N.
  apply: norm_class_local_representatives=> x _.
  case: (pselect (U x))=> hx.
  - by exists U,v; split=> //; split.
  have hxK : ~ K x by move=> hxK; exact: hx (@hKU x hxK).
  have hClosed : closed K := compact_closed (@metric_hausdorff R E) hK.
  have hOpen : @open XT (~` K)%classic :=
      (@inner_norm_openP R X _ hX (~` K)%classic).1 (closed_openC hClosed).
  have hInterior y (hy : ~ K y) : norm_domain_interior NX (~` K)%classic y.
    apply: (norm_domain_interior_neighbourhood GX (~` K)%classic y).2.
    by rewrite openE in hOpen; exact: hOpen y hy.
  exists (~` K)%classic,(fun _ : X => (0:R^o)); split=> //; split; first by [].
  split; first exact: norm_class_constant hInterior.
  by move=> y hy; rewrite (@hOffV y hy).1.
have [G hG] := (@norm_class_firstP R X R^o NX NS GX GS setT v).1 hClass.
have eG : G=V.
  apply: funext=> x.
  case: (pselect (U x))=> hx.
  - have hGx := @norm_differential_restrict R X R^o NX NS setT U v x (G x)
      (fun _ _ => Logic.I) (@hU x hx) (@norm_class_one_differential R X R^o NX NS setT v G hG x Logic.I).
    have hVx := @giusti_10_1_cutoff_differential R X R^o NX NS GX GS U eta f x (J x) (F x)
      (@norm_class_one_differential R X R^o NX NS U eta J hEtaU x hx)
      (@norm_class_one_differential R X R^o NX NS U f F hF x hx).
    have e : hom_comp (@scalar_coefficient_linear_map R R^o (f x)) (J x) = f x*:J x.
      apply: hom_ext=> y; rewrite hom_compE hom_scaleE.
      change (J x y * f x = f x * J x y).
      exact: mulrC.
    rewrite e in hVx.
    exact: (@norm_differential_unique R X R^o NX NS GX GS U v x _ _ hGx hVx).
  have hxK : ~ K x by move=> hxK; exact: hx (@hKU x hxK).
  rewrite (@hOffV x hxK).2.
  have hClosed := compact_closed (@metric_hausdorff R E) hK.
  have hOpen : @open XT (~` K)%classic :=
    (@inner_norm_openP R X _ hX (~` K)%classic).1 (closed_openC hClosed).
  have hIn : norm_domain_interior NX (~` K)%classic x.
    apply: (norm_domain_interior_neighbourhood GX (~` K)%classic x).2.
    by rewrite openE in hOpen; exact: hOpen x hxK.
  have [d [hd hD]] := hIn.
  have hZero := @norm_differential_constant R X R^o NX NS GX GS setT x 0
    (@norm_full_domain_interior R X NX x).
  have hDiff := @norm_differential_local_agreement R X R^o NX NS GX setT setT _ v x 0 d
    hd (fun _ _ => iff_refl _) (fun y hy _ => esym (@hOffV _ (hD y hy)).1) hZero.
  exact: (@norm_differential_unique R X R^o NX NS GX GS setT v x _ _
    (@norm_class_one_differential R X R^o NX NS setT v G hG x Logic.I) hDiff).
by split=> //; rewrite -eG.
Qed.
End SobolevSmoothCutoffField.
