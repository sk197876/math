(** Federer (1969), 4.2.26, p. 431. Degree induction
    for the modular closure theorem reduces each finite-mass
    integral-flat current to a cycle by its literal decomposition. *)
From mathcomp Require Import all_boot all_order all_algebra
  classical_sets reals constructive_ereal.
From Federer Require Import Hom RealNormUP NormMetric NormDifferentialUP
  NormOpenDomainLaws InnerNorm HilbertFormCompactness GrassmannAbbreviations
  EuclideanInnerProduct SmoothCompactSet CurrentSpaces CurrentBoundary
  CurrentBoundarySquared IntegralCurrentClassesUP IntegralCurrentInclusions
  IntegralCurrentMonotone RectifiableCurrentAlgebra
  IntegralCurrentUnionInclusions FlatChainsModNuCongruence
  FlatChainsModNuMass FlatChainsModNuMassApprox FlatChainsModNuSize
  FlatChainsModNuSplit
  FlatChainsModNuVariationNegate NuClosureZeroGlobal.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section NuClosureInduction.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variables n nu : nat.
Local Notation X := (R_n R n).
Local Notation NX := (inner_norm (@euclidean_inner_productP R n)).
Local Notation Full := (fun _ : X => True).
Local Notation hFull := (fun (x : X) (_ : True) =>
  @norm_full_domain_interior R X NX x).
Local Notation C m := (@current_space R h2 n Full hFull m).
Local Notation IF m := (@is_integral_flat_current R h2 n Full hFull m).
Local Notation Rect m := (@is_rectifiable_current R h2 n Full hFull m).
Local Notation bd j := (@current_boundary R h2 n j Full hFull).
Local Notation Mnu m := (@nu_mass R h2 n Full hFull nu m).
Local Notation Cong m := (@nu_congruent R h2 n Full hFull nu m).

(** Source for [nu_closure_finite_mass_statement]: the global
    form of (4.2.16)^nu, Federer 4.2.26, pp. 431–432. The
    existence assertion concerns an actual rectifiable lift. *)
Definition nu_closure_finite_mass_statement m : Prop :=
  forall T : C m, IF m T -> (Mnu m T < +oo)%E ->
  exists S : C m, Rect m S /\ Cong m T S.

(** Source for [nu_closure_finite_mass_of_cycles]: the cycle
    reduction in the proof of 4.2.16, pp. 413–414, used modulo
    nu in 4.2.26, p. 431. Use the integral-flat decomposition
    and apply the ball-boundary argument in each positive degree. *)
Lemma nu_closure_finite_mass_of_cycles :
  (forall j, nu_closure_finite_mass_statement j ->
    forall T : C j.+1, IF j.+1 T -> (Mnu j.+1 T < +oo)%E ->
    bd j T = 0 -> exists S : C j.+1, Rect j.+1 S /\ Cong j.+1 T S) ->
  forall m, nu_closure_finite_mass_statement m.
Proof.
move=> hCycle; elim=> [|j ih]; first exact: nu_closure_zero_global_rectifiable.
move=> T hT hMT.
have [K [A [B [hA [hB e]]]]] := hT.
pose D := bd j.+1 B.
have eD : D = T - A by rewrite e /D addrAC subrr add0r.
have hAF : IF j.+1 A by exists K; exact:
  rectifiable_current_is_integral_flat_supported.
have hBF : IF j.+2 B by exists K; exact:
  rectifiable_current_is_integral_flat_supported.
have hDF : IF j.+1 D := nu_global_boundary_integral_flat hBF.
have hAM : (Mnu j.+1 A < +oo)%E.
  have hA0 := @nu_mass_le_rect_mass R h2 n Full hFull nu K j.+1 A hA.
  have hA1 := (@rectifiable_current_is_flat_finite_mass R h2 n j.+1 Full hFull
    A (ex_intro _ K hA)).2.
  exact: le_lt_trans hA0 hA1.
have hDM : (Mnu j.+1 D < +oo)%E.
  rewrite eD.
  exact: (@nu_mass_sub_finite R h2 n Full hFull nu j.+1 T A hT hAF hMT hAM).
have hDZ : bd j D = 0 := @current_boundary_squared R h2 n j Full hFull B.
have [S [[L hSL] [J hJ]]] := hCycle j ih D hDF hDM hDZ.
exists (A + S); split; last first.
  exists J; by rewrite e -/D opprD addrACA subrr add0r.
pose H := smooth_compact_union K L.
exists H; apply: rectifiable_current_add.
- exact: (@rectifiable_current_compact_monotone R h2 n Full hFull
    K H (fun x hx => or_introl hx) j.+1 A hA).
exact: (@rectifiable_current_compact_monotone R h2 n Full hFull
  L H (fun x hx => or_intror hx) j.+1 S hSL).
Qed.
End NuClosureInduction.
