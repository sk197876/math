(** Federer (1969), 5.2.4, p. 538, estimate of the norm of the
    Taylor remainder by the integral of the norm of its integrand. *)
From mathcomp Require Import all_boot all_order all_algebra reals ring.
From Federer Require Import RealNormUP StieltjesSums StieltjesIntegral
  NormedStieltjesUP.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.

(** Source for [sobolev_taylor_sum_majorant]: the norm estimate of the
    Taylor remainder in Federer 5.2.4, p. 538, first inequality after
    the polynomial terms. On each subinterval the width is
    nonnegative, so the triangle inequality bounds the norm of the
    vector sum by the scalar sum. *)
Lemma sobolev_taylor_sum_majorant (R : realType)
    (Y : lmodType R) (NY : Y -> R) (hNY : is_real_norm NY)
    (F : R -> Y) (g : R -> R^o) (a b : R) (w : seq R) :
  is_tagged_partition a b w ->
  (forall t, a <= t <= b -> NY (F t) <= g t) ->
  NY (normed_stieltjes_sum F id w) <= normed_stieltjes_sum g id w.
Proof.
have [n] := ubnP (size w).
elim: n w a=> // n ih [|t [|u [|t' rest]]] a hSize hPart hBound.
- by case: hPart=> [_ [hOdd _]].
- by rewrite /= (real_seminorm_zero hNY.1).
- by case: hPart=> [_ [hOdd _]].
- have [t'' [rest' [he [hat [htu [hut' hTail]]]]]] := tagged_partition_tail hPart.
  case: he=> ht'' hRest'; subst t'' rest'.
  have hShort : (size (t'::rest) < n)%N by move: hSize; rewrite /= ltnS; exact: ltnW.
  have ht'b : t' <= b.
    by have /andP [_ hh] := tagged_partition_points_bounds hTail (tagged_partition_a_mem hTail).
  have hTailBound z : t' <= z <= b -> NY (F z) <= g z.
    move=> /andP [hz hzb]; apply: hBound.
    by rewrite hzb andbT hat; exact: le_trans htu (le_trans hut' hz).
  have hRest := ih (t'::rest) t' hShort hTail hTailBound.
  have hu : a <= u <= b by rewrite hat htu (le_trans hut' ht'b).
  have hWidth : 0 <= t'-t by rewrite subr_ge0; exact: le_trans htu hut'.
  have hFirst : NY ((t'-t) *: F u) <= (t'-t) * g u.
    rewrite (real_seminorm_scale hNY.1) (ger0_norm hWidth).
    have hHere : NY (F u) <= (g u : R) := hBound u hu.
    exact: (@ler_wpM2l R (t'-t) hWidth _ _ hHere).
  change (NY ((t'-t) *: F u + normed_stieltjes_sum F id (t'::rest)) <=
    (t'-t) * g u + normed_stieltjes_sum g id (t'::rest)).
  exact: le_trans (real_seminorm_triangle hNY.1 _ _) (lerD hFirst hRest).
Qed.

(** Source for [sobolev_taylor_integral_majorant]: the p. 538 estimate
    in Federer 5.2.4 follows by taking the actual tagged-sum limits of the
    preceding comparison. The proof uses the ordinary integral with
    identity integrator for both the vector function and its majorant. *)
Lemma sobolev_taylor_integral_majorant (R : realType)
    (Y : lmodType R) (NY : Y -> R) (hNY : is_real_norm NY)
    (F : R -> Y) (g : R -> R^o) (a b : R) (v : Y) (c : R) :
  has_normed_stieltjes_integral NY F id a b v ->
  has_normed_stieltjes_integral (fun x : R^o => `|x|) g id a b c ->
  (forall t, a <= t <= b -> NY (F t) <= g t) -> NY v <= c.
Proof.
move=> [hab hF] [_ hg] hBound.
apply/ler_addgt0Pr=> e he.
have he2 : 0 < e/2 by rewrite divr_gt0 // ltr0n.
have [dF [hdF hVF]] := hF _ he2.
have [dg [hdg hvg]] := hg _ he2.
have hd : 0 < Num.min dF dg by rewrite lt_min hdF hdg.
have [n hn] := uniform_mesh_small hab hd.
pose w := uniform_partition a b n.
have hw : is_tagged_partition a b w := uniform_partition_is n hab.
have hm : tagged_mesh_lt (Num.min dF dg) w := uniform_partition_mesh (hn _ (leqnn _)).
have hmdF : Num.min dF dg <= dF by rewrite ge_min lexx.
have hmdg : Num.min dF dg <= dg by rewrite ge_min lexx orbT.
have hfM := tagged_mesh_lt_le hmdF hm.
have hgM := tagged_mesh_lt_le hmdg hm.
have hSmall := hVF w hw hfM.
have hUpper : normed_stieltjes_sum g id w <= c + e/2.
  exact: ler_distlDr (ltW (hvg w hw hgM)).
have hVec : NY v <= NY (normed_stieltjes_sum F id w) + e/2.
  have ht := real_seminorm_triangle hNY.1
    (normed_stieltjes_sum F id w) (v - normed_stieltjes_sum F id w).
  rewrite addrC subrK in ht.
  rewrite (real_seminorm_subtract hNY.1 v (normed_stieltjes_sum F id w)) in ht.
  exact: le_trans ht (lerD (lexx _) (ltW hSmall)).
have hh := sobolev_taylor_sum_majorant hNY hw hBound.
have hFinish := le_trans hVec (lerD (le_trans hh hUpper) (lexx (e/2))).
have heq : e/2+e/2=e.
  have -> : e/2+e/2=e*(2*(2 : R)^-1) by ring.
  by rewrite mulfV ?pnatr_eq0 // mulr1.
by rewrite -addrA heq in hFinish.
Qed.
