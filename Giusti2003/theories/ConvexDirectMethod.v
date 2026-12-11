(** Giusti (2003), Theorem 4.6, pp. 131–133. For an autonomous
    differentiable convex integrand, the supporting functional in
    the proof of Theorem 4.4 suffices on the full finite-volume
    domain when both the flux and the gradients are square summable. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets reals topology lra.
From Federer Require Import TensorUP Bilinear InnerProductUP InnerProductLaws
  InnerNorm InnerMetric HilbertSpaceUP ModuleQuotient SubspaceCarrier.
From Giusti2003 Require Import BoundaryHilbertWeakCluster BoundaryTangentialWeakClosure.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section DirectMethod.
Variables (R : realType) (V : lmodType R).
Variable B : V -> V -> R.
Hypotheses (hB : is_inner_product B) (hH : is_hilbert_space hB).
Local Notation N := (inner_norm hB).
Variable F : V -> R.

(** Source for [giusti_4_4_autonomous_support_weak_lower_bound]:
    Giusti (2003), (4.2). The tangent inequality integrates to a
    single Hilbert pairing against the flux at the limit. *)
Lemma giusti_4_4_autonomous_support_weak_lower_bound
    (q : nat -> V) (w : V) a :
  (exists l : V, forall v, F w + B l (v-w) <= F v) ->
  (forall e, 0 < e -> exists j0, forall j, (j0<=j)%N -> F (q j) < a+e) ->
  (forall j0 l e, 0 < e -> exists j, (j0<=j)%N /\ `|B l (q j)-B l w| < e) ->
  F w <= a.
Proof.
move=> [l hL] hf hw.
apply/ler_addgt0Pr=> e he.
have he2 : 0 < e/2 by rewrite divr_gt0 ?ltr0n.
have [j0 hj0] := hf (e/2) he2.
have [j [hj hPair]] := hw j0 l (e/2) he2.
have hE := hj0 j hj.
have hSupp := hL (q j).
rewrite (bilBr (inner_bilinear hB)) in hSupp.
have hNeg := ler_norm (-(B l (q j)-B l w)).
rewrite normrN in hNeg.
lra.
Qed.

Variable W : subspace V.
Hypothesis hW : closed (W : set (inner_metric_space hB)).
Variable g : V.

(** Source for [giusti_4_6_autonomous_dirichlet_minimum]: Giusti
    (2003), Theorem 4.6. A minimizing sequence lives in the affine
    translate of a closed test space. Its weak cluster point still
    has the prescribed trace and minimizes the energy. *)
Theorem giusti_4_6_autonomous_dirichlet_minimum :
  (exists l : R, forall v, W v -> l <= F (g+v)) ->
  (forall a : R, exists C : R, 0 <= C /\
    forall v, W v -> F (g+v) <= a -> N v <= C) ->
  (forall u, exists l : V, forall v, F u + B l (v-u) <= F v) ->
  exists w : V, W w /\ forall v, W v -> F (g+w) <= F (g+v).
Proof.
move=> [lower hLower] hCoercive hSupport.
pose values : set R := (fun v => F (g+v)) @` (W : set V).
have hZero : W (0:V) := @subspace_zero R V W.
have hNonempty : nonempty values by exists (F (g+0)); exists 0.
have hLower' : has_lbound values.
  by exists lower=> _ [v hv <-]; exact: hLower v hv.
have hInf : has_inf values := conj hNonempty hLower'.
pose a := inf values.
have hChoice j : exists v : V, W v /\ F (g+v) < a+(j.+1%:R:R)^-1.
  have he : 0 < (j.+1%:R:R)^-1 by rewrite invr_gt0 ltr0n.
  have [s [v hv <-] hs] := @inf_adherent R values (j.+1%:R:R)^-1 he hInf.
  by exists v.
have [q hq] := choice hChoice.
have [C [hC hBound]] := hCoercive (a+1).
have hBoundQ j : N (q j) <= C.
  apply: hBound (hq j).1 _.
  have hPos : 0 < (j.+1%:R:R) by rewrite ltr0n.
  have hUnit : (j.+1%:R:R) \is a GRing.unit by rewrite unitfE gt_eqF.
  have hOne : (j.+1%:R:R)^-1 <= 1 by rewrite (invr_le1 hUnit hPos) ler1n.
  exact: le_trans (ltW (hq j).2) (lerD (lexx a) hOne).
have [w [hNorm hCluster]] := @giusti_10_5_hilbert_bounded_weak_cluster R V B hB hH q C hC hBoundQ.
have hw : W w.
  apply: (@giusti_10_5_weak_cluster_closed_test_space R V B hB hH W hW q w (fun j => (hq j).1)).
  move=> y e he.
  have [j [_ hj]] := hCluster 0%N [:: y] e he.
  by exists j; apply: hj; rewrite in_cons eqxx.
have hEnergy : F (g+w) <= a.
  apply: (@giusti_4_4_autonomous_support_weak_lower_bound (fun j => g+q j) (g+w) a (hSupport (g+w))).
  - move=> e he.
    pose j0 := Num.bound e^-1.
    have hArch : e^-1 < j0%:R by apply: archi_boundP; rewrite invr_ge0; exact: ltW he.
    exists j0=> j hj.
    have hNat : j0%:R <= (j.+1%:R:R) by rewrite ler_nat; exact: leq_trans hj (leqnSn j).
    have hInv : (j.+1%:R:R)^-1 < e.
      have h := lt_le_trans hArch hNat.
      rewrite invf_plt ?inE //; change (is_true ((0:R) < j.+1%:R)); by rewrite ltr0n.
    have hSum : a+(j.+1%:R:R)^-1 < a+e by rewrite ltrD2l.
    exact: lt_trans (hq j).2 hSum.
  - move=> j0 l e he.
    have [j [hj hPair]] := hCluster j0 [:: l] e he.
    exists j; split; first exact hj.
    have hDiff : B l (g+q j)-B l (g+w) = B l (q j)-B l w.
      by rewrite !(bilDr (inner_bilinear hB)) opprD addrACA subrr add0r.
    rewrite hDiff.
    by apply: hPair; rewrite in_cons eqxx.
exists w; split; first exact hw.
move=> v hv.
apply: le_trans hEnergy _.
apply: (ge_inf hLower').
by exists v.
Qed.
End DirectMethod.
