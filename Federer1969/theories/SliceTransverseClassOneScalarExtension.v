(** Federer (1969), 4.3.11, pp. 448–449. The class-one
    scalar weight extends from an open neighbourhood of
    the compact support without changing its local germ.
    Use the compact cutoff of 3.1.13, pp. 224–225, and
    the class-one product argument of 4.1.14, p. 372. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets reals topology.
From Federer Require Import RealNormUP NormMetric NormDifferentialUP NormClassOneUP
  NormOpenDomainLaws NormRegularity NormBoundedLinearTopology NormCutoffProductClass HilbertFormCompactness
  GrassmannAbbreviations EuclideanInnerProduct InnerNorm FiniteCoordinates
  CompactSupportFunctionUP SmoothCompactSet SmoothCompactCutoffUP SmoothCompactCutoffExistence.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import GRing.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section TransverseClassOneScalarExtension.
Variable R : realType.
Variable n : nat.
Local Notation X := (R_n R n).
Local Notation N := (inner_norm (@euclidean_inner_productP R n)).
Local Notation hN := (inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation XT := (real_norm_metric_space hN).
Local Notation A := (fun t:R^o => `|t|).
Local Notation hA := (@scalar_absolute_value_norm R).
Variable U : set XT.
Hypothesis hU : forall x, U x -> norm_domain_interior N U x.
Variable K : smooth_compact_set hN U.
Variable a : X -> R.
Hypothesis ha : norm_class_one N A U a.

(** Source for [slice_transverse_compact_class_one_scalar_extension]:
    use the class-one weight of Federer 4.3.11, p. 448,
    on an open neighbourhood of the compact current support. *)
Theorem slice_transverse_compact_class_one_scalar_extension :
  exists (b : X -> R) (W : set XT),
    open W /\ smooth_compact_carrier K `<=` W /\ W `<=` U /\
    norm_class_one N A setT b /\ (forall x, W x -> b x=a x).
Proof.
have [chi hChi] := @smooth_compact_cutoff_exists R X N hN n
  (@coordinate_basis R n) (@coordinate_basisP R n) U K hU.
have [V [hV [hKV hOne]]] := smooth_cutoff_neighbourhood_plateau hChi.
pose S := @real_function_support R XT chi.
have hSU : S `<=` U := smooth_cutoff_support_in_domain hChi.
have hOff x : ~S x -> chi x=0 := @real_function_zero_off_support R XT chi x.
have hFinite := (@norm_class_firstP R X R^o N A hN hA U a).2 ha.
pose b (x : X) := chi x *: (a x : R^o).
have hB := @norm_class_cutoff_product R X R^o N A hN hA U S chi a 1%N
  hFinite (smooth_cutoff_class hChi 1%N) (@real_function_support_closed R XT chi) hSU hOff.
have hOpenU : @open XT U.
  rewrite openE=> x hx.
  exact: ((@norm_domain_interior_neighbourhood R X N hN U x).1 (@hU x hx)).
exists b,(V `&` U); split; first exact: openI hV hOpenU.
split.
- move=> x hx; split; [exact: hKV x hx|exact: smooth_compact_in_domain K x hx].
split; first by move=> x [_ hx].
split.
- exact: ((@norm_class_firstP R X R^o N A hN hA setT b).1 hB).
by move=> x [hx _]; rewrite /b (@hOne x hx) scale1r.
Qed.
End TransverseClassOneScalarExtension.
