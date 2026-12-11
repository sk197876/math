(** Federer (1969), 3.1.11, pp. 220 and 223: the
    commuting mixed second derivatives used for the minor
    integral in 5.2.3, p. 536. *)
From mathcomp Require Import all_boot all_order all_algebra reals classical_sets.
From Federer Require Import Hom RealNormUP NormRegularity NormClassHigherUP
  NormDifferentialUP NormDifferentialDirectional ContinuousMultilinearSealed
  NormHigherDifferentialSymmetricForm NormHigherSymmetricFormUP NormHigherFormIteratedDirections
  NormIteratedDirectionalUP NormIteratedDirectionalLaws SymmetricAlgebra.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section MixedDirectionals.
Variable R : realType.
Variables X Y : lmodType R.
Variables (NX : X -> R) (NY : Y -> R).
Hypotheses (hNX : is_real_norm NX) (hNY : is_real_norm NY).
Local Notation Z := (fun j => @ContinuousMultilinear.space R j X Y NX NY hNX hNY).
Local Notation ev := (fun j => @ContinuousMultilinear.evaluation R j X Y NX NY hNX hNY).
Local Notation ZN := (fun j => @ContinuousMultilinear.norm R j X Y NX NY hNX hNY).
Local Notation hZ := (fun j => @ContinuousMultilinear.laws R j X Y NX NY hNX hNY).
Variable f : X -> Y.
Variable D : X -> Hom X Y.
Hypothesis hD : forall a, has_norm_differential NX NY setT f a (D a).
Hypothesis hC : norm_class hNX hNY setT f 2%N.

(** Source for [elliptic_mixed_directionals_commute]: symmetry
    of the second differential of Federer 3.1.11, p. 220,
    gives equality of the actual mixed derivatives in the two
    integrations by parts in 5.2.3, p. 536. *)
Theorem elliptic_mixed_directionals_commute a v w (Dv Dw : Hom X Y) :
  has_norm_differential NX NY setT (fun x => D x v) a Dv ->
  has_norm_differential NX NY setT (fun x => D x w) a Dw ->
  Dv w = Dw v.
Proof.
move=> hv hw.
have hFirst (u x : X) : has_norm_iterated_directional NY setT f [:: u] x (D x u).
  exists f; split; first by move=> y z [_ ->].
  split.
  - exists 1; split; first exact: ltr01.
    by move=> t _; exists (f (x+t*:u)); split.
  - exact (@norm_differential_directional_limit R X Y NX NY hNX hNY
      setT f x (D x) (hD x) u).
have hSecond (u s : X) (Q : Hom X Y) :
    has_norm_differential NX NY setT (fun x => D x u) a Q ->
    has_norm_iterated_directional NY setT f [:: s; u] a (Q s).
  move=> hQ; exists (fun x => D x u); split.
  - move=> x y hy.
    exact (@norm_iterated_directional_unique R X Y NY hNY setT f [::u] x
      (D x u) y (hFirst u x) hy).
  split.
  - exists 1; split; first exact: ltr01.
    move=> t _; exists (D (a + t *: s) u); exact: hFirst.
  - exact (@norm_differential_directional_limit R X Y NX NY hNX hNY
      setT (fun x => D x u) a Q hQ s).
have [_ [H [hH _]]] := hC.
have hHa := hH a Logic.I.
have [Phi hForm] := @norm_higher_differential_form_exists R X Y NX NY hNX hNY
  Z ev ZN hZ setT f 2%N a (H a) hHa.
have hVW := @norm_higher_form_iterated_directions R X Y NX NY hNX hNY
  Z ev ZN hZ setT f 2%N [:: w; v] a Phi erefl hForm.
have hWV := @norm_higher_form_iterated_directions R X Y NX NY hNX hNY
  Z ev ZN hZ setT f 2%N [:: v; w] a Phi erefl hForm.
have hPermutation : perm_eq (rev [:: w; v]) (rev [:: v; w]).
  change (is_true (perm_eq ([:: v] ++ [:: w]) ([:: w] ++ [:: v]))).
  by rewrite (perm_catC [:: v] [:: w]) perm_refl.
rewrite (symmetric_word_permutation hPermutation) in hVW.
have h1 := @norm_iterated_directional_unique R X Y NY hNY setT f [::w;v] a
  (Dv w) _ (hSecond v w Dv hv) hVW.
have h2 := @norm_iterated_directional_unique R X Y NY hNY setT f [::v;w] a
  (Dw v) _ (hSecond w v Dw hw) hWV.
by rewrite h1 h2.
Qed.
End MixedDirectionals.
