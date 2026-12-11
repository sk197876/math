(** Federer (1969), 4.1.30, p. 388:
    the preceding actual Lipschitz image preserves
    each finite sum of compact chart
    currents. Reuse its public linear map
    on the original fixed compact flat
    space; no hidden representative operation is used. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals topology.
From Federer Require Import ModuleQuotient Hom RealNormUP NormMetric NormDifferentialUP
  InnerNorm HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct
  LipschitzUP SmoothCompactSet CurrentSpaces FlatCurrentsUP FlatCurrentClosure
  FlatCurrentSpaces LinearSubspaceRepresentationUP CurrentLipschitzCompactImage
  CurrentCompactLipschitzPushforwardSealed CurrentFlatLipschitzPushforwardSealed
  CurrentFlatLipschitzPushforwardBasic.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import GRing.Theory.
Local Open Scope ring_scope.
Section FlatImageFiniteSums.
Variable R:realType.
Hypothesis h2:(1+1:R)!=0.
Variables n nu m:nat.
Local Notation X:=(R_n R n).
Local Notation Y:=(R_n R nu).
Local Notation NX:=(inner_norm (@euclidean_inner_productP R n)).
Local Notation NY:=(inner_norm (@euclidean_inner_productP R nu)).
Local Notation hNX:=(inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation hNY:=(inner_norm_real_norm (@euclidean_inner_productP R nu)).
Variables (U:X->Prop) (V:Y->Prop).
Hypothesis hU:forall x,U x->norm_domain_interior NX U x.
Hypothesis hV:forall y,V y->norm_domain_interior NY V y.
Variable F:X->Y.
Hypothesis hImage:forall x,U x->V (F x).
Hypothesis hLocal:@is_locally_metric_lipschitz R
  (real_norm_metric_space hNX) (real_norm_metric_space hNY) U F.
Variable K:smooth_compact_set hNX U.
Local Notation C:=(@current_space R h2 n U hU m).
Local Notation FlatK:=(@is_flat_current_supported_in R h2 n m U hU K).
Local Notation Flat:=(@is_flat_current R h2 n m U hU).
Local Notation Push:=(@CurrentFlatLipschitzPushforward.value R h2 n nu m
  U V hU hV F hImage hLocal).

(** Source for [current_flat_same_index_image_finite_sum]:
    actual finite image sums in the
    compact-chart reduction of 4.1.30, p. 388.
    Empty finite families are included. All
    supplied flatness witnesses are arbitrary and
    the original same-K carrier remains opaque. *)
Theorem current_flat_same_index_image_finite_sum
    (I:finType) (P:I->C) (hK:forall i,FlatK (P i))
    (hP:forall i,Flat (P i)) (hSum:Flat (\sum_i P i)):
  Push (\sum_i P i) hSum=\sum_i Push (P i) (hP i).
Proof.
pose W:=@flat_current_space R h2 n m U hU K.
pose inc:=@flat_current_inclusion R h2 n m U hU K.
pose hW:=@flat_current_space_laws R h2 n m U hU K.
pose targetK:=@current_lipschitz_compact_image R n nu U V hU F hImage hLocal K.
pose targetInc:=@flat_current_inclusion R h2 nu m V hV targetK.
pose map:=@CurrentCompactLipschitzPushforward.map R h2 n nu m U V hU hV
  F hImage hLocal K.
have hPreimage i:exists z:W,inc z = P i.
  exact: (@subspace_representation_full R C W
    (@flat_current_subspace R h2 n m U hU K) inc hW (P i) (hK i)).
have[z hZ]:=choice hPreimage.
have hMember i:FlatK (inc (z i)):=
  @subspace_representation_member R C W
    (@flat_current_subspace R h2 n m U hU K) inc hW (z i).
have hMemberGlobal i:Flat (inc (z i)) by exists K;exact:hMember.
have hEach i:Push (P i) (hP i)=targetInc (map (z i)).
  have hEqual:P i=inc (z i):=esym (hZ i).
  have hFirst:=@current_flat_lipschitz_pushforward_congruence
    R h2 n nu m U V hU hV F hImage hLocal
      (P i) (inc (z i)) (hP i) (hMemberGlobal i) hEqual.
  apply:(eq_trans hFirst).
  rewrite (@CurrentFlatLipschitzPushforward.compact_value
    R h2 n nu m U V hU hV F hImage hLocal
      (inc (z i)) (hMemberGlobal i) K (hMember i)).
  exact:(@CurrentCompactLipschitzPushforward.value_map
    R h2 n nu m U V hU hV F hImage hLocal K (z i) (hMember i)).
have hIncSum:inc (\sum_i z i)=\sum_i inc (z i).
  change (hom_as_linear inc (\sum_i z i)=\sum_i hom_as_linear inc (z i)).
  exact:linear_sum.
have hInput:(\sum_i P i)=inc (\sum_i z i).
  rewrite hIncSum;apply:eq_bigr=>i _;exact:esym (hZ i).
have hSumMember:FlatK (inc (\sum_i z i)):=
  @subspace_representation_member R C W
    (@flat_current_subspace R h2 n m U hU K) inc hW (\sum_i z i).
have hSumGlobal:Flat (inc (\sum_i z i)) by exists K.
have hFirst:=@current_flat_lipschitz_pushforward_congruence
  R h2 n nu m U V hU hV F hImage hLocal
    (\sum_i P i) (inc (\sum_i z i)) hSum hSumGlobal hInput.
apply:(eq_trans hFirst).
rewrite (@CurrentFlatLipschitzPushforward.compact_value
  R h2 n nu m U V hU hV F hImage hLocal
    (inc (\sum_i z i)) hSumGlobal K hSumMember).
rewrite (@CurrentCompactLipschitzPushforward.value_map
  R h2 n nu m U V hU hV F hImage hLocal K (\sum_i z i) hSumMember).
have hMapSum:map (\sum_i z i)=\sum_i map (z i).
  change (hom_as_linear map (\sum_i z i)=\sum_i hom_as_linear map (z i)).
  exact:linear_sum.
have hTargetSum:targetInc (\sum_i map (z i))=\sum_i targetInc (map (z i)).
  change (hom_as_linear targetInc (\sum_i map (z i))=
    \sum_i hom_as_linear targetInc (map (z i))).
  exact:linear_sum.
rewrite hMapSum hTargetSum;apply:eq_bigr=>i _;exact:esym (hEach i).
Qed.
End FlatImageFiniteSums.
