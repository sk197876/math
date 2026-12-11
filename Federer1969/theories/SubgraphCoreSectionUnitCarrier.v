(** Federer (1969), 4.5.9 (5),(14), pp. 482 and 493. On an open
    patch where the original variation is unit Hausdorff mass,
    a finite rectifiable integer density has that unit mass. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals constructive_ereal topology lra.
From Federer Require Import MeasureUP MeasureBasic MeasureRestriction
  MeasureRestrictionSupport MeasureAlmostUP MeasureAlmostBasic
  MeasureDensityUP MeasureDensity MeasureDensityNullSets
  NonnegativeDensitySetLowerBound RealFiniteDensityIntegral
  SummableRealFunctionUP.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

(** Source for [subgraph_core_section_unit_carrier]: the locally
    rectifiable representation used in Federer 4.5.9 (14), p. 493,
    has the same Hausdorff carrier, up to a null set on the patch,
    and unit mass there by (5) and 4.1.28(4), p. 385. *)
Lemma subgraph_core_section_unit_carrier (R : realType) (X : choiceType)
    (H : set X -> \bar R) (hH : is_measure H) (C A W : set X) (k : X -> R) :
  (H A < +oo)%E -> (forall x, 0 <= k x) ->
  measure_almost_everywhere_on H A [set x | exists q : nat,
    (0 < q)%N /\ k x = q%:R] ->
  (forall B : set X, B `<=` W ->
    measure_with_density (measure_restrict H A) (real_total_integrand k) B =
      H (C `&` B)) ->
  measure_almost_everywhere_on H W [set x |
    (A x <-> C x) /\ (A x -> k x = 1)].
Proof.
move=> hFin hPos hInt hEq.
pose mu := measure_restrict H A.
pose nu := measure_with_density mu (real_total_integrand k).
have hm : is_measure mu := measure_restrict_is_measure hH A.
have hDensity : is_measure_density mu (real_total_integrand k) nu :=
  measure_with_density_laws mu _.
have hD := real_finite_density_total_laws hDensity.
have hLower B c (hc : 0 < c) (hB : forall x, B x -> c <= k x) :
    (c%:E * mu B <= nu B)%E.
  apply: (@nonnegative_density_set_lower_bound R X mu nu hm
    (fun x => (k x)%:E) B c hD _ hc) => x.
  - by rewrite lee_fin; exact: hPos.
  by rewrite lee_fin; exact: hB.
pose D1 := (C `\` A) `&` W.
pose D2 := (A `\` C) `&` (W `&` [set x | 1 <= k x]).
pose D3 := A `&` (W `&` [set x | 2 <= k x]).
have hD1 : H D1 = 0%E.
  have hMu0 : mu D1 = 0%E.
    exact: (@measure_restrict_outside_null R X H hH A D1
      (fun x hx hA => hx.1.2 hA)).
  have hNu0 := @measure_density_null_set R X mu nu hm _ D1 hDensity hMu0.
  change (nu D1 = 0%E) in hNu0.
  rewrite /nu (hEq D1 (fun x hx => hx.2)) in hNu0.
  have e : C `&` D1 = D1.
    apply/seteqP; split=> x; first by move=> [].
    by move=> hx; split; first exact: hx.1.1.
  by rewrite e in hNu0.
have hD2 : H D2 = 0%E.
  have e : A `&` D2 = D2.
    apply/seteqP; split=> x; first by move=> [].
    by move=> hx; split; first exact: hx.1.1.
  have e0 : C `&` D2 = set0.
    apply/seteqP; split=> x; last by move=> [].
    by move=> [hCx hx]; case: (hx.1.2 hCx).
  have h := hLower D2 1 ltr01 (fun x hx => hx.2.2).
  rewrite mul1e /nu (hEq D2 (fun x hx => hx.2.1)) e0 (measure_empty hH)
    /mu /measure_restrict e in h.
  by apply/eqP; rewrite eq_le h (measure_nonnegative hH).
have hD3 : H D3 = 0%E.
  have e : A `&` D3 = D3.
    apply/seteqP; split=> x; first by move=> [].
    by move=> hx; split; first exact: hx.1.
  have hTwo : 0 < (2 : R) by rewrite ltr0n.
  have h := hLower D3 2 hTwo (fun x hx => hx.2.2).
  rewrite /nu (hEq D3 (fun x hx => hx.2.1)) /mu /measure_restrict e in h.
  have hUp := @measure_mono R X H hH (C `&` D3) D3 (fun x hx => hx.2).
  have hLe := le_trans h hUp.
  have h0 := measure_nonnegative hH D3.
  have hFinite : (H D3 < +oo)%E.
    exact: le_lt_trans (measure_mono hH (fun x (hx : D3 x) => hx.1)) hFin.
  pose a := fine (H D3).
  have ea : H D3 = a%:E by rewrite /a fineK // (ge0_fin_numE h0).
  rewrite ea lee_fin in h0.
  rewrite ea -EFinM lee_fin in hLe.
  have ha : a = 0 by lra.
  by rewrite ea ha.
pose E := (D1 `|` D2) `|` D3.
have hE : H E = 0%E := measure_null_union hH
  (measure_null_union hH hD1 hD2) hD3.
have hNotE : measure_almost_everywhere H (~` E).
  by rewrite /measure_almost_everywhere setCK.
apply: (measure_almost_everywhere_on_implication _ _ _).2.
apply: (measure_almost_everywhere_mono hH _
  (measure_almost_everywhere_and hH
    ((measure_almost_everywhere_on_implication _ _ _).1 hInt) hNotE))
  => x [hx hNot] hxW.
have hFromA : A x -> C x.
  move=> hxA; apply: contrapT => hnC; apply: hNot; left; right.
  have [q [hq e]] := hx hxA.
  split; first by split.
  split; first exact: hxW.
  change (1 <= k x); by rewrite e ler1n.
have hToA : C x -> A x.
  move=> hxC; apply: contrapT => hnA; apply: hNot; left; left; by split.
split; first by split.
move=> hxA; have [q [hq e]] := hx hxA.
case: q hq e => [|[|q]] hq e.
- by move: hq; rewrite ltnn.
- by rewrite e.
exfalso; apply: hNot; right; split; first exact: hxA.
split; first exact: hxW.
change (2 <= k x); by rewrite e ler_nat.
Qed.
