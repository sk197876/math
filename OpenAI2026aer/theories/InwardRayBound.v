(** OpenAI (2026), Lemma 8.1. The length of the interval of active dilations. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals constructive_ereal ereal topology
  set_interval lra ring realfun normedtype.
From Federer Require Import RealMetricBackground.
From OpenAI2026aer Require Import RadialKernel RadialWeights InwardCollarDepth InwardRayWeight
  ContactAction ContactInterval.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports numFieldNormedType.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section InwardRayBound.
Variable R : realType.
Local Notation line := (real_line_metric R).
Local Notation I := (@aer_contact_integral R).
Local Notation depth := (@aer_inward_depth R).


(** Source for [aer_inward_support_integral]: blueprint eq:in:radialfield.
    If the integrand is nonzero at t, retain only the interval
    of radius five times h about t. The two remaining intervals
    have zero integral. *)
Lemma aer_inward_support_integral (g : line -> line) (h M : R) :
  0 < h -> 0 <= M -> continuous g ->
  (forall t, 1 <= t <= 2 -> `|g t| <= M) ->
  (forall t u, 1 <= t <= 2 -> 1 <= u <= 2 ->
    g t <> 0 -> g u <> 0 -> `|t-u| <= 4*h) ->
  `|I 1 2 g| <= 10*h*M.
Proof.
move=> hp mn cg cap width.
have zero a b (ab : a <= b) (van : forall t, a <= t <= b -> g t = 0) : I a b g = 0.
  have test t (ht : a <= t <= b) : 0 <= g t <= 0 by rewrite (van t ht) lexx.
  have ord := @aer_contact_integral_order R a b 0 0 g ab cg test.
  by rewrite mul0r -eq_le eq_sym in ord; exact (eqP ord).
case: (pselect (exists t : R, 1 <= t <= 2 /\ g t <> 0))=> nonzero; last first.
  have vanish t (ht : 1 <= t <= 2) : g t = 0.
    by apply: contrapT; move=> ne; apply: nonzero; exists t.
  rewrite (zero 1 2 (ltac:(by lra)) vanish) normr0.
  exact (mulr_ge0 (mulr_ge0 (ler0n R 10) (ltW hp)) mn).
have [t [ht nz]] := nonzero.
have [t1 t2] := andP ht.
pose a := Num.max 1 (t-5*h).
pose b := Num.min 2 (t+5*h).
have a1 : 1 <= a by rewrite /a le_max lexx.
have a2 : t-5*h <= a by rewrite /a le_max lexx orbT.
have at0 : a <= t by rewrite /a ge_max t1 /=; lra.
have b1 : b <= 2 by rewrite /b ge_min lexx.
have b2 : b <= t+5*h by rewrite /b ge_min lexx orbT.
have tb : t <= b by rewrite /b le_min t2 /=; lra.
have ab := le_trans at0 tb.
have left : I 1 a g = 0.
  case: (leP (t-5*h) 1)=> lo.
  - by rewrite /a (max_l lo) (aer_contact_integral_self _ cg).
  apply: (zero _ _ a1)=> u /andP[up ua].
  apply: contrapT=> nu.
  have hu := andb_true_intro (conj up (le_trans ua (le_trans at0 t2))).
  have diff := width t u ht hu nz nu.
  rewrite ler_norml in diff.
  have hi := (andP diff).2.
  rewrite /a (max_r (ltW lo)) in ua; lra.
have right : I b 2 g = 0.
  case: (leP 2 (t+5*h))=> hi.
  - by rewrite /b (min_l hi) (aer_contact_integral_self _ cg).
  apply: (zero _ _ b1)=> u /andP[ub u2].
  apply: contrapT=> nu.
  have hu := andb_true_intro (conj (le_trans (le_trans t1 tb) ub) u2).
  have diff := width t u ht hu nz nu.
  rewrite ler_norml in diff.
  have lo := (andP diff).1.
  rewrite /b (min_r (ltW hi)) in ub; lra.
have test u (hu : a <= u <= b) : -M <= g u <= M.
  have [ua ub] := andP hu.
  by rewrite -ler_norml; exact (cap u (andb_true_intro (conj (le_trans a1 ua) (le_trans ub b1)))).
have ord := @aer_contact_integral_order R a b (-M) M g ab cg test.
rewrite mulNr -ler_norml in ord.
rewrite -(@aer_contact_integral_cat R 1 a 2 g a1 (le_trans ab b1) cg) left add0r
  -(@aer_contact_integral_cat R a b 2 g ab b1 cg) right addr0.
apply: (le_trans ord); rewrite mulrC; apply: (ler_wpM2r mn); lra.
Qed.

(** Source for [aer_inward_integral_weight]: blueprint eq:in:radialfield.
    The second inequality is used when a derivative falls on
    the wider cutoff. The factor h squared is the length estimate
    for the thin interval of dilation parameters. *)
Theorem aer_inward_integral_weight (p : nat) (r s h M : R) (g : line -> line) :
  0 < r -> 0 <= s -> r^+2 <= 2*s -> 0 < h -> 0 <= M -> continuous g ->
  (forall t, 1 <= t <= 2 -> g t <> 0 ->
    0 <= depth r (t^+2*s) <= 4*h^+2 /\
    `|g t| <= M*aer_phi p r (t^+2*s)) ->
  `|I 1 2 g| <= 10*h^+2*(M*aer_phi p r s) /\
  (h <= depth r s -> `|I 1 2 g| <= 10*h^+2*(M*((4*h)^+p*aer_phi p r s))).
Proof.
move=> rp sn high hp mn cg support.
have width t u (ht : 1 <= t <= 2) (hu : 1 <= u <= 2) nt nu :=
  aer_inward_ray_support rp high (andP ht).1 (andP hu).1
    (support t ht nt).1 (support u hu nu).1.
have wp := (andP (aer_phi_bounds p r sn)).1.
have bound W (wn : 0 <= W)
    (test : forall t, 1 <= t <= 2 -> 0 <= depth r (t^+2*s) <= 4*h^+2 ->
      aer_phi p r (t^+2*s) <= W) :
    `|I 1 2 g| <= 10*h^+2*(M*W).
  apply: (aer_inward_support_integral (exprn_gt0 2 hp) (mulr_ge0 mn wn) cg _ width).
  move=> t ht; case: (pselect (g t = 0))=> nt.
  - by rewrite nt normr0 (mulr_ge0 mn wn).
  have [active le] := support t ht nt.
  exact (le_trans le (ler_wpM2l mn (test t ht active))).
split.
- apply: (bound _ wp)=> t ht _.
  exact (aer_inward_phi_ray p r sn (andP ht).1).
move=> collar.
have wn := mulr_ge0 (exprn_ge0 p (mulr_ge0 (ler0n R 4) (ltW hp))) wp.
apply: (bound _ wn)=> t ht active.
exact (aer_inward_phi_collar p (ltW hp) collar (andP active).2).
Qed.
End InwardRayBound.
