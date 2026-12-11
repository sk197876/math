(** Federer (1969), 4.1.30, p. 388:
    the preceding Lipschitz image operation preserves
    mass convergence within one compact flat
    index, hence preserves the original weak
    limit. Reuse the finite-mass difference estimate
    of 4.1.14 and the mass-to-weak law;
    the candidate limit need not have finite mass. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals constructive_ereal topology lra.
From Federer Require Import ModuleQuotient Hom RealNormUP NormMetric NormDifferentialUP
  InnerNorm HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct
  LipschitzUP OpenLocalLipschitzCompact SmoothCompactSet CurrentSpaces
  CurrentMassSealed CurrentMassWeakConvergence CurrentWeakSequenceLimit
  FlatCurrentsUP FlatCurrentClosure FlatCurrentFinite
  CurrentFlatLipschitzPushforwardSealed CurrentFlatLipschitzPushforwardBasic
  CurrentNormalLipschitzMassBound.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.
Section FlatImageMassLimit.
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
Variable F:X->Y.
Hypothesis hImage:forall x,U x->V (F x).
Hypothesis hLocal:@is_locally_metric_lipschitz R
  (real_norm_metric_space hNX) (real_norm_metric_space hNY) U F.
Variable K:smooth_compact_set hNX U.
Local Notation C:=(@current_space R h2 n U hU m).
Local Notation FlatK:=(@is_flat_current_supported_in R h2 n m U hU K).
Local Notation Flat:=(@is_flat_current R h2 n m U hU).
Local Notation M:=(@CurrentMass.value R h2 n m U hU).
Local Notation Push:=(@CurrentFlatLipschitzPushforward.value R h2 n nu m
  U V hU hV F hImage hLocal).
Local Notation Laws:=(@CurrentFlatLipschitzPushforward.laws R h2 n nu m
  U V hU hV F hImage hLocal).

(** Source for [current_flat_same_index_mass_limit_image_weak]:
    passage to countably many chart images
    in 4.1.30, p. 388. Only
    the original common compact flat index
    and mass of the differences are
    used. No normality or finite mass
    of the limiting current is assumed. *)
Theorem current_flat_same_index_mass_limit_image_weak
    (P:nat->C) (T:C)
    (hP:forall i,FlatK (P i)) (hT:FlatK T)
    (hPGlobal:forall i,Flat (P i)) (hTGlobal:Flat T):
  (forall epsilon:R,0<epsilon->exists N,forall i,(N<=i)%N->
    (M (T-P i)<epsilon%:E)%E)->
  @is_current_weak_sequence_limit R h2 nu m V hV
    (fun i=>Push (P i) (hPGlobal i)) (Push T hTGlobal).
Proof.
move=>hMass.
have[Lip [hLip hBound]]:=@norm_open_local_lipschitz_compact
  R X Y NX NY hNX hNY U F (smooth_compact_carrier K) hU hLocal
    (smooth_compact_is_compact K) (smooth_compact_in_domain K).
pose c:=Lip^+m.
have hC:0<=c:=exprn_ge0 m (ltW hLip).
apply:(@current_mass_convergence_is_weak R h2 nu m V hV
  (fun i=>Push (P i) (hPGlobal i)) (Push T hTGlobal)).
move=>epsilon hEpsilon.
have hDenominator:0<c+1 by lra.
pose delta:=epsilon/(c+1).
have hDelta:0<delta by rewrite /delta divr_gt0.
have[N hN]:=hMass delta hDelta.
exists N=>i hNi.
have hSmall:=hN i hNi.
have hFinite:(M (T-P i) < +oo)%E:=lt_trans hSmall (ltry delta).
have hResidual:FlatK (T-P i).
  change ((@flat_current_subspace R h2 n m U hU K) (T-P i)).
  exact: (@subspace_sub R C (@flat_current_subspace R h2 n m U hU K) T (P i) hT (hP i)).
have hResidualGlobal:Flat (T-P i) by exists K.
pose residualImage:=Push (T-P i) hResidualGlobal.
have hOriginal:=@current_flat_lipschitz_image_mass_bound
  R h2 n nu m U V hU hV F hImage hLocal K (T-P i) residualImage Lip
    hResidual hFinite ((Laws (T-P i) hResidualGlobal).2 K hResidual) hBound.
have hDifference:=@current_flat_lipschitz_pushforward_subtract
  R h2 n nu m U V hU hV F hImage hLocal T (P i)
    hTGlobal (hPGlobal i) hResidualGlobal.
rewrite /residualImage hDifference in hOriginal.
have hUpper:(@CurrentMass.value R h2 nu m V hV
    (Push T hTGlobal-Push (P i) (hPGlobal i))<=c%:E*delta%:E)%E.
  apply:(le_trans hOriginal).
  apply:lee_wpmul2l;first by rewrite lee_fin.
  exact:ltW hSmall.
apply:(le_lt_trans hUpper).
rewrite -EFinM lte_fin.
have hStrict:c*delta<(c+1)*delta.
  rewrite (ltr_pM2r hDelta);lra.
have hEndpoint:(c+1)*delta=epsilon.
  by rewrite mulrC /delta divfK ?gt_eqF.
by rewrite hEndpoint in hStrict.
Qed.
End FlatImageMassLimit.
