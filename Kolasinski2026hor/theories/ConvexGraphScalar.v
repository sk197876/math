(** MK2, Lemma 5.3. Apply the mean-value theorem on the two
    subsegments to obtain strict convexity from the positive Hessian. *)
From mathcomp Require Import all_boot all_order all_algebra classical_sets set_interval reals lra ring
  topology normedtype derive.
From Federer Require Import RealCurveDerivativeUP.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports numFieldNormedType.Exports.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Lemma mk2_actual_scalar_derivative (R : realType) (f : R -> R) (a d : R) :
  has_real_curve_derivative f a d -> is_derive a 1 f d.
Proof.
move=> hd.
have hC : ((fun h:R=>h^-1 *: ((f \o shift a) (h *: (1:R)) - f a)) @ (0:R)^') --> d.
  apply/cvgrPdist_lt=> e he.
  have [r [hr hR]] := hd e he.
  rewrite near_withinE; apply/nbhs_ballP; exists r; first exact hr.
  move=> h hh hh0.
  have hN : `|h|<r by move: hh; rewrite /ball /= sub0r normrN.
  have hn : 0<`|h| by rewrite normr_gt0.
  have hLim := hR h (introT andP (conj hn hN)).
  rewrite /shift /= /GRing.scale /= mulr1 [h+a]addrC [h^-1*_]mulrC.
  by rewrite distrC; exact hLim.
have hDer : derivable f a (1:R).
  rewrite /derivable; apply/cvg_ex; by exists d.
split; first exact hDer.
exact: cvg_lim hC.
Qed.

Lemma mk2_5_3_strict_scalar_chord (R : realType) (f d D : R -> R) :
  (forall t : R, 0<=t<=1 -> is_derive t 1 f (d t)) ->
  (forall t : R, 0<=t<=1 -> is_derive t 1 d (D t)) ->
  (forall t : R, 0<t<1 -> 0<D t) ->
  forall t : R, 0<t<1 -> f t < (1-t)*f 0+t*f 1.
Proof.
move=> hf hd hPos t /andP [ht hT].
have hMVT (g g' : R -> R) (a b : R) :
    0<=a -> b<=1 -> a<b ->
    (forall x : R, 0<=x<=1 -> is_derive x 1 g (g' x)) ->
    exists2 c, a<c<b & g b-g a = g' c*(b-a).
  move=> ha hb hab hg.
  have hD (x : R) : x \in `]a,b[%R -> is_derive x 1 g (g' x).
    move=> hx; have /andP [hx0 hx1] : a < x < b by move: hx; rewrite in_itv.
    rename hx0 into hxL; rename hx1 into hxU.
    exact: hg _ (introT andP (conj (le_trans ha (ltW hxL)) (le_trans (ltW hxU) hb))).
  have hC : {within `[a,b], continuous g}.
    apply: continuous_in_subspaceT.
    apply/in_setP=> x hx.
    have /andP [hxL hxU] : a <= x <= b by move: hx; rewrite set_itvcc.
    have he := hg _ (introT andP (conj (le_trans ha hxL) (le_trans hxU hb))).
    have [heD _] := he.
    have hxD := (derivable1_diffP g x).1 heD.
    exact: (differentiable_continuous hxD).
  have [c hc h] := @MVT R g g' a b hab hD hC.
  exists c=> //; by move: hc; rewrite in_itv.
have [a /andP [ha hA] hGa] := hMVT f d 0 t (lexx _) (ltW hT) ht hf.
have [b /andP [hb hB] hGb] := hMVT f d t 1 (ltW ht) (lexx _) hT hf.
have [c /andP [hc hC] hGc] := hMVT d D a b (ltW ha) (ltW hB) (lt_trans hA hb) hd.
have hCp : 0<D c := hPos _ (introT andP (conj (lt_trans ha hc) (lt_trans hC hB))).
have hAB : 0<b-a by rewrite subr_gt0; exact: lt_trans hA hb.
have hDiff : 0<d b-d a by rewrite hGc mulr_gt0.
have hOrd : d a<d b by move: hDiff; rewrite subr_gt0.
rewrite subr0 in hGa.
have hGap : 0<t*(1-t)*(d b-d a) by rewrite !mulr_gt0 // subr_gt0.
have he0 : f 0 = f t-d a*t by lra.
have he1 : f 1 = f t+d b*(1-t) by lra.
have hEq : (1-t)*f 0+t*f 1-f t=t*(1-t)*(d b-d a) by rewrite he0 he1; ring.
by rewrite -subr_gt0 hEq.
Qed.
