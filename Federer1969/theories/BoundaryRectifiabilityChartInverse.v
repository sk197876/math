(** Federer (1969), 4.2.15, p. 413, lines 1–2: "Using 2.10.43 we
    extend (psi_j | K_j)^-1 to a map g : R^n -> R^m with
    Lip(g) <= 2."  For a compact chart (K, psi) of 3.2.18, p. 255,
    with lambda = 2, the inverse of psi on psi(K) has Lipschitz
    constant at most 2, and Kirszbraun's theorem 2.10.43, p. 201,
    extends it with the same constant; then psi o g is the identity
    on psi(K) and Lip(psi o g) <= 4. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals topology lra.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct
  InnerNorm InnerMetric LipschitzUP LipschitzBasic LipschitzConstant
  KirszbraunTheorem RectifiableCompactChartsUP.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section ChartInverse.
Variable R : realType.
Variables m n : nat.
Local Notation IS := (inner_metric_space (@euclidean_inner_productP R m)).
Local Notation IT := (inner_metric_space (@euclidean_inner_productP R n)).
Variables (K : set IS) (psi : IS -> IT).
Hypothesis hChart : is_uniform_compact_rectifiable_chart 2 K psi.

(** Source for [chart_inverse_extension]: the extension g of
    (psi | K)^-1 with Lip(g) <= 2, Federer 4.2.15, p. 413,
    line 1, by 2.10.43, p. 201. *)
Lemma chart_inverse_extension :
  exists g : IT -> IS, is_metric_lipschitz_bound setT g 2 /\
    forall x, K x -> g (psi x) = x.
Proof.
have hInv := rectifiable_chart_inverse_bound hChart.
have hInj x y : K x -> K y -> psi x = psi y -> x = y.
  move=> hx hy hxy; have := hInv x y hx hy.
  rewrite hxy subrr inner_norm0 mulr0 => h.
  apply/eqP; rewrite -subr_eq0.
  rewrite -(inner_norm_eq0 (@euclidean_inner_productP R m)).
  by rewrite eq_le h inner_norm_nonnegative.
pose f (y : IT) : IS :=
  match pselect (exists x, K x /\ psi x = y) with
  | left h => projT1 (cid h)
  | right _ => 0
  end.
have hf x : K x -> f (psi x) = x.
  move=> hx; rewrite /f; case: pselect => [h|h]; last first.
    by exfalso; apply: h; exists x.
  have [hx' hpsi] := projT2 (cid h).
  exact: hInj hx' hx hpsi.
have hLip : is_metric_lipschitz (psi @` K) f.
  exists 2; split; first by rewrite ltr0n.
  split; first by rewrite ler0n.
  move=> _ _ [x hx <-] [y hy <-]; rewrite (hf x hx) (hf y hy).
  exact: hInv x y hx hy.
have [g [hGlobal [hAgree hConst]]] := @federer_2_10_43 R n m (psi @` K) f hLip.
exists g; split.
  split; first by rewrite ler0n.
  move=> x y _ _.
  apply: le_trans
    (metric_lipschitz_constant_attained hGlobal Logic.I Logic.I) _.
  apply: ler_wpM2r; first exact: mdist_ge0.
  rewrite hConst; apply: metric_lipschitz_constant_minimal.
  split; first by rewrite ler0n.
  move=> _ _ [u hu <-] [v hv <-]; rewrite (hf u hu) (hf v hv).
  exact: hInv u v hu hv.
by move=> x hx; rewrite hAgree; [exact: hf | exists x].
Qed.

(** Source for [chart_retraction_bound]: Lip(psi o g) <= 4,
    Federer 4.2.15, p. 413, line 13. *)
Lemma chart_retraction_bound (g : IT -> IS) :
  is_metric_lipschitz_bound setT g 2 ->
  is_metric_lipschitz_bound setT (fun x => psi (g x)) 4.
Proof.
move=> [_ hg]; have [_ hpsi] := rectifiable_chart_global_bound hChart.
split; first by rewrite ler0n.
move=> x y _ _.
apply: le_trans (hpsi (g x) (g y) Logic.I Logic.I) _.
have h4 : (4 : R) = 2 * 2 by rewrite -natrM.
rewrite h4 -mulrA; apply: ler_wpM2l; first by rewrite ler0n.
exact: hg x y Logic.I Logic.I.
Qed.
End ChartInverse.
