(** Federer (1969), 4.1.32, p. 392: apply
    the actual Lipschitz image to the preceding
    alternating finite face sum. Package the already
    proved 4.1.14 linearity on the original flat
    union; do not choose a new image operation.
     *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals topology.
From Federer Require Import Hom ModuleQuotient SubspaceCarrier
  RealNormUP NormMetric NormDifferentialUP InnerNorm HilbertFormCompactness
  GrassmannAbbreviations EuclideanInnerProduct LipschitzUP CurrentSpaces
  FlatCurrentsUP FlatCurrentUnion CurrentFlatLipschitzPushforwardSealed
  CurrentFlatLipschitzPushforwardBasic.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import GRing.Theory.
Local Open Scope ring_scope.

Section CurrentFlatLipschitzFiniteSum.
Variable R:realType.
Hypothesis h2:(1+1:R)!=0.
Variables n nu m:nat.
Local Notation X:=(R_n R n).
Local Notation Y:=(R_n R nu).
Local Notation NX:=(inner_norm (@euclidean_inner_productP R n)).
Local Notation NY:=(inner_norm (@euclidean_inner_productP R nu)).
Local Notation hNX:=(inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation hNY:=(inner_norm_real_norm (@euclidean_inner_productP R nu)).
Variables (U:set X) (V:set Y).
Hypothesis hU:forall x,U x->norm_domain_interior NX U x.
Hypothesis hV:forall y,V y->norm_domain_interior NY V y.
Variable f:X->Y.
Hypothesis hImage:forall x,U x->V (f x).
Hypothesis hLocal:@is_locally_metric_lipschitz R
  (real_norm_metric_space hNX) (real_norm_metric_space hNY) U f.
Local Notation C:=(@current_space R h2 n U hU m).
Local Notation D:=(@current_space R h2 nu V hV m).
Local Notation Flat:=(@is_flat_current R h2 n m U hU).
Local Notation Push:=(@CurrentFlatLipschitzPushforward.value R h2 n nu m
  U V hU hV f hImage hLocal).
Local Notation FS:=(@flat_current_union_subspace R h2 n m U hU).
Local Notation F:=(@subspace_space R C FS).
Local Notation inc:=(@subspace_inclusion R C FS).

(** Source for [flat_image_hom]: the original
    4.1.14 linearity on p. 371 gives a
    linear map on the actual flat-union carrier,
    supporting the finite faces in 4.1.32,
    p. 392. *)
Local Definition flat_image_hom:Hom F D.
Proof.
refine (@HomMap R F D (fun z=>Push (inc z) (subspace_valP z)) _).
apply/asboolP=>c z w.
have hImageSum : inc (c*:z+w) = c*:inc z+inc w by rewrite linearD linearZ.
pose hFlatSum := @flat_current_linear_combination R h2 n m U hU c (inc z) (inc w)
  (subspace_valP z) (subspace_valP w).
exact (eq_trans
  (@current_flat_lipschitz_pushforward_congruence R h2 n nu m U V hU hV f hImage hLocal
    (inc (c*:z+w)) (c*:inc z+inc w) (subspace_valP (c*:z+w)) hFlatSum hImageSum)
  (@current_flat_lipschitz_pushforward_linear R h2 n nu m U V hU hV f hImage hLocal
    c (inc z) (inc w) (subspace_valP z) (subspace_valP w))).
Defined.

(** Source for [current_flat_lipschitz_weighted_sum]:
    the original flat image preserves every finite
    weighted sum, used for the face induction in
    Federer 4.1.32, p. 392. All current
    and sum membership witnesses are accepted. *)
Theorem current_flat_lipschitz_weighted_sum q (a:'I_q->R) (T:'I_q->C)
    (hT:forall i,Flat (T i)) (hSum:Flat (\sum_i a i*:T i)):
  Push (\sum_i a i*:T i) hSum=\sum_i a i*:Push (T i) (hT i).
Proof.
pose t:'I_q->F:=fun i=>@subspace_lift R C FS (T i) (hT i).
pose z:F:=\sum_i a i*:t i.
have hValue:inc z=\sum_i a i*:T i.
  rewrite /z linear_sum;apply:eq_bigr=>i _;exact:linearZ.
have hCompare:=@current_flat_lipschitz_pushforward_congruence R h2 n nu m
  U V hU hV f hImage hLocal (inc z) (\sum_i a i*:T i)
  (subspace_valP z) hSum hValue.
rewrite -hCompare.
change (flat_image_hom z=\sum_i a i*:Push (T i) (hT i)).
rewrite -(hom_as_linearE flat_image_hom z) /z linear_sum.
apply:eq_bigr=>i _; rewrite linearZ hom_as_linearE.
have hTerm := @current_flat_lipschitz_pushforward_congruence R h2 n nu m U V
  hU hV f hImage hLocal (inc (t i)) (T i) (subspace_valP (t i)) (hT i) (erefl _).
exact (congr1 (fun s:D=>a i*:s) hTerm).
Qed.
End CurrentFlatLipschitzFiniteSum.
