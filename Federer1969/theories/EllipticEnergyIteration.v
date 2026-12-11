(** Federer (1969), 5.2.5, p. 539, the radii and iteration
    used in the first conclusion. *)
From mathcomp Require Import all_boot all_order all_algebra reals constructive_ereal lra ring.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.

(** Source for [elliptic_iterate_local_energy_bound]: the
    equally spaced radii in Federer 5.2.5, p. 539, from
    rho to r. The case of equal derivative orders uses
    monotonicity of the ball norm. The iteration multiplies
    extended-real bounds by nonnegative factors. *)
Lemma elliptic_iterate_local_energy_bound (R : realType) (K : R)
    (L : nat -> R -> \bar R) (p q : nat) (r rho : R) :
  0 <= K -> 0 < r -> r < rho -> (p <= q)%N ->
  (forall i u v, 0 < u -> u <= v -> v <= rho -> (L i u <= L i v)%E) ->
  (forall i u v, 0 < u -> u < v -> v <= rho ->
    (L i.+1 u <= (K / (v-u))%:E * L i v)%E) ->
  (L q r <= ((K * (q-p)%N%:R / (rho-r))^+(q-p))%:E * L p rho)%E.
Proof.
move=> hK hr hrr hpq hMono hStep.
pose n := (q-p)%N.
have hq : q = (p+n)%N by rewrite /n addnC subnK.
rewrite -/n {1}hq.
case hn : n => [|j].
- rewrite addn0 expr0 mul1e.
  exact: hMono p r rho hr (ltW hrr) (lexx rho).
pose d := (rho-r) / j.+1%:R.
have hGap : 0 < rho-r by rewrite subr_gt0.
have hCount : (0 < j.+1%:R :> R) by rewrite ltr0n.
have hd : 0 < d := divr_gt0 hGap hCount.
pose u l := rho-l%:R*d.
have hEnd : u j.+1 = r.
  rewrite /u /d [j.+1%:R * _]mulrC divfK ?gt_eqF //.
  by rewrite subKr.
have hStart : u 0%N = rho by rewrite /u mul0r subr0.
have hDecrease l : u l - u l.+1 = d.
  rewrite /u -addn1 natrD; ring.
have hRange l (hl : (l<=j.+1)%N) : r <= u l.
  have hCast : (l%:R <= j.+1%:R :> R) by rewrite ler_nat.
  have hMul := ler_wpM2r (ltW hd) hCast.
  rewrite -hEnd /u; lra.
have hUpper l : u l <= rho.
  rewrite /u lerBlDr lerDl; exact: mulr_ge0 (ler0n R l) (ltW hd).
have hFactor : (0 <= (K/d)%:E)%E by rewrite lee_fin; exact: divr_ge0 hK (ltW hd).
have hIter l : (l<=j.+1)%N ->
    (L (p+l)%N (u l) <= ((K/d)^+l)%:E * L p rho)%E.
  elim: l=> [|l ih] hl.
  - by rewrite hStart addn0 expr0 mul1e.
  - have hPos : 0 < u l.+1 := lt_le_trans hr (hRange l.+1 hl).
    have hLess : u l.+1 < u l.
      by rewrite -subr_gt0 hDecrease.
    have hOne := hStep (p+l)%N (u l.+1) (u l) hPos hLess (hUpper l).
    rewrite -addnS hDecrease in hOne.
    have hPrior := ih (leq_trans (leqnSn l) hl).
    have h := le_trans hOne (lee_wpmul2l hFactor hPrior).
    by rewrite muleA -EFinM -exprS in h.
have hCoefficient : K/d = K*j.+1%:R/(rho-r).
  rewrite /d invfM invrK; ring.
have hFinal := hIter j.+1 (leqnn _).
by rewrite hEnd hCoefficient in hFinal.
Qed.
