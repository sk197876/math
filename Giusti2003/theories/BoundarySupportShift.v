(** Giusti (2003), Proposition 10.1 and Theorem 10.3, (10.8).
    The compact cutoff support and its translates remain inside
    the chosen patch for one common range of small steps. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct
  InnerNorm InnerMetric HilbertFormCompactness RealNormUP NormMetric
  NormDifferentialUP CompactNormDomainRadius EuclideanDistributionMeasureContext.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section BoundarySupportShift.
Variables (R : realType) (m : nat).
Local Notation X := (R_n R m).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation NX := (inner_norm hX).
Local Notation GX := (inner_norm_real_norm hX).
Local Notation E := (inner_metric_space hX).
Local Notation T := (real_norm_metric_space GX).
Variables (K A : set E).
Hypotheses (hK : compact K) (hKA : K `<=` A)
  (hA : forall x, A x -> norm_domain_interior NX A x).

Theorem giusti_10_3_patch_support_small_translates :
  exists d : R, 0 < d /\ forall (e : X) (t : R), NX e <= 1 -> `|t| < d ->
    (forall x, K x -> A x /\ A (x+t*:e)) /\
    (forall x, K x \/ K (x+(-t)*:e) -> A x).
Proof.
have hKT := continuous_compact (continuous_subspaceT (@euclidean_distribution_inner_to_norm R m)) hK.
change (@compact T ((fun x : X => x) @` K)) in hKT.
rewrite image_id in hKT.
have [d [hd hMargin]] := @norm_compact_uniform_domain_radius R X NX GX A K hKT
  (fun x hx => @hA x (@hKA x hx)).
exists d; split=> // e t he ht.
have hStep : NX (t*:e) < d.
  rewrite inner_normZ; apply: le_lt_trans _ ht.
  by move: (@ler_wpM2l R (`|t|) (normr_ge0 _) _ _ he); rewrite mulr1.
have hf x (hx : K x) : A (x+t*:e) := @hMargin x (t*:e) hx hStep.
split; first by move=> x hx; split; [exact: hKA hx | exact: hf hx].
move=> x [hx|hx]; first exact: hKA hx.
have h := @hf _ hx.
by rewrite -addrA scaleNr addNr addr0 in h.
Qed.
End BoundarySupportShift.
