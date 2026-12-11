(** Federer (1969), 5.2.3, p. 534: the coefficient field
    takes values in the normed space of symmetric two-forms.
    Its evaluation on two continuous fields is continuous
    on the original open domain. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals constructive_ereal lra ring.
From Federer Require Import Bilinear BilinearNegation RealNormUP NormClassOneUP
  SymmetricForms SymmetricOperatorNorm EllipticSystemForms EllipticEnergyComparison.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.

(** Source for [is_elliptic_coefficient_continuous]: the
    continuity of A with coefficient norm of 1.10.5, p. 47,
    in the hypotheses of Federer 5.2.3, pp. 534–535. *)
Definition is_elliptic_coefficient_continuous (R : realType) (X V : lmodType R)
    (NX : X -> R) (N : V -> R) (hN : is_real_norm N)
    (U : set X) (A : X -> S_m V R^o 2) :=
  forall x, U x -> forall e : R, 0 < e -> exists d : R, 0 < d /\
    forall y, U y -> NX (y - x) < d ->
      (symmetric_operator_norm hN.1 (fun r : R^o => (`|r|)%R)
        (A y - A x)%R < e%:E)%E.

(** Source for [elliptic_coefficient_energy_continuous]: the
    scalar evaluation in the definition of B, Federer 5.2.3,
    p. 534, is continuous when its two vector fields are
    continuous. This also applies to the frozen cylinder
    integrands on p. 535, using the original operator norm. *)
Theorem elliptic_coefficient_energy_continuous (R : realType) (X V : lmodType R)
    (NX : X -> R) (N : V -> R) (hN : is_real_norm N)
    (U : set X) (A : X -> S_m V R^o 2) (M : R) (f g : X -> V) :
  0 <= M ->
  (forall x, U x -> (symmetric_operator_norm hN.1 (fun r : R^o => (`|r|)%R)
      (A x) <= M%:E)%E) ->
  is_elliptic_coefficient_continuous NX hN U A ->
  norm_class_zero NX N U f -> norm_class_zero NX N U g ->
  norm_class_zero NX (fun a : R^o => `|a|) U
    (fun x => elliptic_form_value (A x) (f x) (g x)).
Proof.
move=> hM hBound hA hF hG x hx.
have [hUx hFnear] := hF x hx.
have hGnear := (hG x hx).2.
split; first exact: hUx.
move=> eps hEps.
pose P := N (f x).
pose Q := N (g x).
have hP : 0 <= P := real_seminorm_nonnegative hN.1 _.
have hQ : 0 <= Q := real_seminorm_nonnegative hN.1 _.
pose L := 1 + P * Q + M * Q + M * (P+1).
have hL : 0 < L.
  rewrite /L.
  have hPQ := mulr_ge0 hP hQ.
  have hMQ := mulr_ge0 hM hQ.
  have hMF := mulr_ge0 hM (addr_ge0 hP (@ler01 R)).
  lra.
pose e := Order.min 1 (eps / L).
have he : 0 < e by rewrite /e lt_min ltr01 divr_gt0.
have he1 : e <= 1 by rewrite /e ge_min lexx.
have heL : e <= eps / L by rewrite /e ge_min lexx orbT.
have [a [ha haLocal]] := hA x hx e he.
have [b [hb hbLocal]] := hFnear e he.
have [c [hc hcLocal]] := hGnear e he.
exists (Order.min a (Order.min b c)); split.
- by rewrite !lt_min ha hb hc.
move=> z hz; rewrite !lt_min=> /andP [hza /andP [hzb hzc]].
pose y := x + z.
have hy : U y := hz.
have hYZ : y - x = z by rewrite /y (addrAC x z (- x)) subrr add0r.
have hby := hbLocal z hz hzb.
have hcy := hcLocal z hz hzc.
change (is_true (N (f y - f x) < e)) in hby.
change (is_true (N (g y - g x) < e)) in hcy.
have hyNear : NX (y-x) < a by rewrite hYZ.
have hCoeff := haLocal y hy hyNear.
have hTrig := real_seminorm_triangle hN.1 (f y - f x) (f x).
rewrite subrK in hTrig.
have hFY : N (f y) <= P+1.
  apply: le_trans hTrig _.
  rewrite (addrC P 1).
  exact: lerD (le_trans (ltW hby) he1) (lexx P).
pose B := elliptic_form_value (A y).
pose C := elliptic_form_value (A x).
have hB := (elliptic_form_symmetric_bilinear (A y)).1.
have hSplit : B (f y) (g y) - C (f x) (g x) =
    B (f y - f x) (g x) + B (f y) (g y - g x) +
      (B (f x) (g x) - C (f x) (g x)).
  rewrite /B (bilBl hB) (bilBr hB).
  change (B (f y) (g y) - C (f x) (g x) =
    (B (f y) (g x)-B (f x) (g x)) + (B (f y) (g y)-B (f y) (g x)) +
    (B (f x) (g x)-C (f x) (g x))); ring.
change (is_true (`|B (f y) (g y) - C (f x) (g x)| < eps)).
rewrite hSplit.
have hD := @elliptic_form_value_bound R V N hN (A y - A x) e (ltW hCoeff)
  (f x) (g x).
rewrite elliptic_form_value_sub in hD.
have hP1 := @elliptic_form_value_bound R V N hN (A y) M (hBound y hy)
  (f y - f x) (g x).
have hP2 := @elliptic_form_value_bound R V N hN (A y) M (hBound y hy)
  (f y) (g y - g x).
have hA1 := ler_wpM2r hQ (ler_wpM2l hM (ltW hby)).
have hA2 := ler_pM (mulr_ge0 hM (real_seminorm_nonnegative hN.1 (f y)))
  (real_seminorm_nonnegative hN.1 (g y-g x)) (ler_wpM2l hM hFY) (ltW hcy).
have hTerms := lerD (lerD (le_trans hP1 hA1) (le_trans hP2 hA2)) hD.
have hTri := le_trans (ler_normD _ _)
  (lerD (ler_normD (B (f y - f x) (g x)) (B (f y) (g y-g x)))
    (lexx (`|B (f x) (g x) - C (f x) (g x)|))).
have hFinal : M * e * Q + M * (P+1) * e + e * P * Q < eps.
  have hScale := ler_wpM2r (ltW hL) heL.
  have hTop : (eps / L) * L = eps by rewrite -mulrA mulVf ?mulr1 // gt_eqF.
  rewrite hTop in hScale.
  have hEq : M * e * Q + M * (P+1) * e + e * P * Q = e * L - e by rewrite /L; ring.
  rewrite hEq; lra.
exact: le_lt_trans (le_trans hTri hTerms) hFinal.
Qed.
