(** OpenAI (2026), Lemma 7.1. Passage to the limit over rectangular sums *)
From mathcomp Require Import all_boot all_order all_algebra finmap
  boolp classical_sets functions reals topology ring lra.
From Federer Require Import RealNormUP NormMetric CompleteMetricUP.
From Federer Require Import ScalarRestriction ComplexScalarUP ComplexScalarSealed
  ComplexScalarLaws ComplexModulus ComplexScalarNorm ComplexScalarNormCompleteness.
From OpenAI2026aer Require Import FitSumUP FitGrid.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory ComplexScalarTheory.
Local Open Scope classical_set_scope.
Local Open Scope fset_scope.
Local Open Scope ring_scope.

Section FitProductLimit.
Variables (R : realType) (m : nat).
Local Notation L := {ffun 'I_m -> int}.
Local Notation C := (ComplexScalars.C R).
Local Notation emb := (ComplexScalars.embed R).
Local Notation CR := (restricted_space emb C^o).
Local Notation ii := (ComplexScalars.ii R).
Local Notation N := (@complex_modulus R).
Local Notation gn := (@complex_modulus_real_norm R).
Local Notation coeff := (L -> C).

Local Notation G := (@aer_fit_grid m).
Local Notation sum I := (@aer_fit_sum R I CR N).

(** Source for [aer_fit_grid_limit]: blueprint eq:ce:inverse.
    Exhaust the frequencies in every coordinate by the same
    finite subset of the integers. *)
Definition aer_fit_grid_limit (u : {fset int} -> C) (x : C) :=
  forall e : R, 0 < e -> exists A : {fset int}, forall B : {fset int},
    A `<=` B -> N (u B-x) < e.
Local Notation lim := aer_fit_grid_limit.

(** Source for [aer_fit_grid_product]: blueprint eq:ce:inverse.
    Products preserve convergence along the grids. *)
Lemma aer_fit_grid_product u v x y :
  lim u x -> lim v y -> lim (fun B => u B*v B) (x*y).
Proof.
move=> hx hy e ep.
pose L := 1+N y+N x.
have xp := complex_modulus_ge0 x.
have yp := complex_modulus_ge0 y.
have lp : 0 < L by rewrite /L; lra.
pose d := Num.min 1 (e/L).
have dp : 0 < d by rewrite /d lt_min ltr01 divr_gt0.
have one : d <= 1 by rewrite /d ge_min lexx.
have cap : d <= e/L by rewrite /d ge_min lexx orbT.
have [A lo] := hx d dp.
have [B hi] := hy d dp.
exists (A `|` B)=> D sub.
have h := lo D (fsubset_trans (fsubsetUl A B) sub).
have k := hi D (fsubset_trans (fsubsetUr A B) sub).
have near := real_seminorm_triangle gn.1 (v D-y) y.
rewrite subrK in near.
have vn : N (v D) <= 1+N y by lra.
have first : N (u D-x)*N (v D) < d*(1+N y).
  apply: le_lt_trans (ler_wpM2l (complex_modulus_ge0 _) vn) _.
  by rewrite (ltr_pM2r (ltac:(by lra) : 0 < 1+N y)).
have second := ler_wpM2l xp (ltW k).
have eqn : u D*v D-x*y = (u D-x)*v D + x*(v D-y) by ring.
rewrite eqn; apply: le_lt_trans (real_seminorm_triangle gn.1 _ _) _.
rewrite !complex_modulus_mul.
apply: lt_le_trans (ltr_leD first second) _.
by rewrite [N x*d]mulrC -mulrDr; move: cap; rewrite ler_pdivlMr.
Qed.

(** Source for [aer_fit_grid_all]: blueprint eq:ce:inverse.
    Take a finite product over the coordinates. *)
Lemma aer_fit_grid_all (u : 'I_m -> {fset int} -> C) (x : 'I_m -> C) :
  (forall i, lim (u i) (x i)) ->
  lim (fun B => \prod_(i<m) u i B) (\prod_(i<m) x i).
Proof.
move=> full.
suff whole (s : seq 'I_m) :
    lim (fun B => \prod_(i <- s) u i B) (\prod_(i <- s) x i)
  by exact: whole.
elim: s=> [|i s ih].
- move=> e ep; exists fset0=> B _.
  by rewrite !big_nil subrr (real_seminorm_zero gn.1).
have same : (fun B => \prod_(j <- i::s) u j B) =
    (fun B => u i B*(\prod_(j <- s) u j B)).
  by apply: funext=> B; rewrite big_cons.
by rewrite same big_cons; exact (aer_fit_grid_product (full i) ih).
Qed.

(** Source for [aer_fit_grid_identification]: blueprint eq:ce:inverse.
    The unrestricted sum agrees with the limit along the grids. *)
Lemma aer_fit_grid_identification (a : L -> C) x y :
  sum _ a x ->
  lim (fun A => \sum_(k <- G A) a k) y -> x = y.
Proof.
move=> full grids.
apply: subr0_eq; apply/eqP; rewrite -complex_modulus_eq0.
case: (eqVneq (N (x-y)) 0)=> [//|ne].
have pos : 0 < N (x-y) by rewrite lt0r ne complex_modulus_ge0.
pose e := N (x-y)/2.
have ep : 0 < e by rewrite /e; lra.
have [D low] := full e ep.
have [A hit] := aer_fit_grid_cover D.
have [B high] := grids e ep.
pose H := A `|` B.
pose z := \sum_(k <- G H) a k.
have left : N (z-x) < e := low _ (hit _ (fsubsetUl A B)).
have right : N (z-y) < e := high H (fsubsetUr A B).
have tri := real_seminorm_triangle gn.1 (x-z) (z-y).
rewrite addrA subrK (real_seminorm_subtract gn.1 x z) in tri.
by rewrite /e in left right; exfalso; lra.
Qed.

(** Source for [aer_fit_grid_factor_limit]: blueprint eq:ce:inverse.
    A summable product family has sum equal to the product
    of the coordinate sums. *)
Theorem aer_fit_grid_factor_limit (u : 'I_m -> int -> C) (x : 'I_m -> C) y :
  (forall i, sum _ (u i) (x i)) ->
  sum _ (fun k : L => \prod_(i<m) u i (k i)) y ->
  y = \prod_(i<m) x i.
Proof.
move=> single full.
apply: (aer_fit_grid_identification full).
have same : (fun B => \sum_(k <- G B) \prod_(i<m) u i (k i)) =
    (fun B => \prod_(i<m) \sum_(n <- B) u i n).
  by apply: funext=> B; rewrite aer_fit_grid_factor.
rewrite same.
exact (@aer_fit_grid_all (fun i B => \sum_(n <- B) u i n) x single).
Qed.
End FitProductLimit.
