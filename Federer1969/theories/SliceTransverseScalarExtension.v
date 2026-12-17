(** Federer (1969), 4.3.11, p. 449: preserve the weight
    and its support near the compact source of the slice.
    The compact cutoff and zero extension are those of
    3.1.13, pp. 224–225. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals topology.
From Federer Require Import RealNormUP NormMetric NormDifferentialUP NormClassOneUP NormOpenDomainLaws NormBoundedLinearTopology
  NormRegularity NormClassHigherLocal NormClassHigherDerivative NormClassHigherRestriction
  NormClassZeroArithmetic NormClassZeroScalarProduct HilbertFormCompactness GrassmannAbbreviations
  EuclideanInnerProduct InnerNorm FiniteCoordinates CompactSupportFunctionUP
  SmoothCompactSet SmoothCompactCutoffUP SmoothCompactCutoffExistence SmoothZeroExtension.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

(** Source for [slice_transverse_support_agreement]: the
    support of the scalar weight at the original chart
    points in Federer 4.3.11, p. 448. *)
Lemma slice_transverse_support_agreement (R : realType) (X : topologicalType)
    (a b : X->R) (W : set X) :
  open W -> (forall x,W x -> a x=b x) ->
  forall x,W x -> (@real_function_support R X a x <-> @real_function_support R X b x).
Proof.
move=> hW he x hx.
have hOne (p q : X->R) : (forall y,W y -> p y=q y) ->
    @real_function_support R X p x -> @real_function_support R X q x.
  move=> hpq hP B hB.
  have hN := (@filterI _ _ (nbhs_filter x) _ _ (open_nbhs_nbhs (conj hW hx)) hB).
  have [y [hy [hyW hyB]]] := hP (W `&` B) hN.
  exists y; split; last exact: hyB.
  change (q y<>0); by rewrite -(@hpq y hyW).
by split; [apply: hOne|apply: hOne=> y hy; exact: esym (@he y hy)].
Qed.

Section ScalarExtension.
Variable R : realType.
Variable N : nat.
Local Notation X := (R_n R N).
Local Notation NX := (inner_norm (@euclidean_inner_productP R N)).
Local Notation hNX := (inner_norm_real_norm (@euclidean_inner_productP R N)).
Local Notation XT := (real_norm_metric_space hNX).
Local Notation NC := (fun t:R^o=>`|t|).
Local Notation hNC := (@scalar_absolute_value_norm R).
Variable U : set XT.
Hypothesis hU : forall x,U x -> norm_domain_interior NX U x.
Variable K : smooth_compact_set hNX U.
Variable a : X->R.
Hypothesis ha : norm_class_zero NX NC U a.

(** Source for [slice_transverse_compact_scalar_extension]:
    the actual scalar weight in the transverse formula
    of Federer 4.3.11, p. 449, on a neighbourhood of
    the compact support of the original current. *)
Theorem slice_transverse_compact_scalar_extension :
  exists (b : X->R) (W : set XT),
    open W /\ smooth_compact_carrier K `<=` W /\ W `<=` U /\
    norm_class_zero NX NC setT b /\ (forall x,W x -> b x=a x).
Proof.
have [tau hTau] := @smooth_compact_cutoff_exists R X NX hNX N
  (@coordinate_basis R N) (@coordinate_basisP R N) U K hU.
have [W [hW [hKW hOne]]] := smooth_cutoff_neighbourhood_plateau hTau.
pose S := @real_function_support R XT tau.
have hSU : S `<=` U := smooth_cutoff_support_in_domain hTau.
have hTau0 := (@norm_class_zeroP R X R^o NX NC hNX hNC setT tau).1 (smooth_cutoff_class hTau 0%N).
have hTauU := @norm_class_zero_open_restriction R X R^o NX NC setT U tau (subsetT _) hU hTau0.
pose c x := tau x*a x.
have hc := @norm_class_zero_scalar_product R X R^o NX NC hNC U tau a hTauU ha.
pose b := @norm_zero_extended_function X R^o U c.
have hBc x : U x -> b x=c x := @norm_zero_extended_function_on X R^o U c x.
have hZero x : ~S x -> b x=0.
  move=> hx; case: (pselect (U x))=> hy.
  - by rewrite (@hBc x hy) /c (real_function_zero_off_support hx) mul0r.
  exact: (@norm_zero_extended_function_off X R^o U c x hy).
have hB : norm_class_zero NX NC setT b.
  apply: (@norm_class_zero_local R X R^o NX NC setT b)=> x _.
  case: (pselect (U x))=> hx.
  - exists U; split=> //; split; first exact: subsetT _.
    exact: (@norm_class_zero_domain_agreement R X R^o NX NC U c b
      (fun x hx=>esym (@hBc x hx)) hc).
  have hxS : (~` S) x by move=> hxS; exact: hx (@hSU x hxS).
  exists (~` S); split=> //; split; first exact: subsetT _.
  have hO : @open XT (~` S) := closed_openC (@real_function_support_closed R XT tau).
  have hInt v : (~` S) v -> norm_domain_interior NX (~` S) v.
    by move=> hv; apply/(@norm_domain_interior_neighbourhood R X NX hNX (~` S) v);
      exact: open_nbhs_nbhs (conj hO hv).
  apply: (@norm_class_zero_domain_agreement R X R^o NX NC (~` S) (fun _=>0) b
    (fun v hv=>esym (@hZero v hv))).
  exact: (@norm_class_zero_constant R X R^o NX NC hNC (~` S) 0 hInt).
exists b,(W `&` U); split.
- have hOpenU : @open XT U by rewrite openE=> x hx;
    exact: ((@norm_domain_interior_neighbourhood R X NX hNX U x).1 (@hU x hx)).
  exact: openI hW hOpenU.
split.
- by move=> x hx; split; [exact: hKW x hx|exact: (@smooth_compact_in_domain R X NX hNX U K x hx)].
split; first by move=> x hx; exact: hx.2.
split; first exact: hB.
by move=> x hx; rewrite (@hBc x hx.2) /c (@hOne x hx.1) mul1r.
Qed.
End ScalarExtension.
