(** Federer (1969), 4.2.26, pp. 427 and 431. Pass ordinary
    mass bounds with convergent scalar majorants to the actual
    modular flat limit in a fixed compact factor. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets reals constructive_ereal.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct
  RealNormUP NormDifferentialUP InnerNorm HilbertFormCompactness
  SmoothCompactSet CurrentSpaces CurrentMassSealed IntegralCurrentClassesUP
  RectifiableCurrentApproximationUP FlatChainsModNuMass
  ExtendedRealOrderLimit
  NuDeformationLimitFlat NuDeformationLimitSupportMass.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section NuDeformationUnitMassLimit.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variable n : nat.
Local Notation X := (R_n R n).
Local Notation NX := (inner_norm (@euclidean_inner_productP R n)).
Local Notation hNX := (inner_norm_real_norm (@euclidean_inner_productP R n)).
Variable U : set X.
Hypothesis hU : forall x, U x -> norm_domain_interior NX U x.
Variables nu m : nat.
Variable K : smooth_compact_set hNX U.
Local Notation C := (@current_space R h2 n U hU m).
Local Notation IF := (@is_integral_flat_current_supported_in R h2 n U hU m K).
Local Notation Rect :=
  (@is_rectifiable_current_supported_in R h2 n m U hU K).
Local Notation M := (@CurrentMass.value R h2 n m U hU).
Local Notation Mnu := (@nu_mass R h2 n U hU nu m).

(** Source for [nu_deformation_supported_rectifiable_limit]:
    the compact factor and the actual approximants to which
    the lower semicontinuity of Federer 4.2.26, p. 427,
    applies for the deformation on p. 431. *)
Definition nu_deformation_supported_rectifiable_limit (T : C)
    (Ts : nat -> C) :=
  IF T /\ (forall i, Rect (Ts i)) /\
  @nu_deformation_flat_limit R h2 n U hU nu K m T Ts.

(** Source for [nu_deformation_supported_rectifiable_limit_mass]:
    apply the lower semicontinuity of Federer 4.2.26, p. 427,
    to convergent majorants of the ordinary masses on p. 431. *)
Lemma nu_deformation_supported_rectifiable_limit_mass (T : C)
    (Ts : nat -> C) (v : nat -> \bar R) c :
  nu_deformation_supported_rectifiable_limit T Ts ->
  (forall i, (M (Ts i) <= v i)%E) -> extended_order_limit v c ->
  (Mnu T <= c)%E.
Proof.
move=> [hT [hTs hLim]] hM hV.
apply: (@nu_deformation_limit_rectifiable_mass_le R h2 n U hU nu m K T Ts
  hT hLim c hTs).
move=> b hb; have [N hN] := hV.2 b hb.
exists N=> i hi.
exact: le_trans (hM i) (ltW (hN i hi)).
Qed.
End NuDeformationUnitMassLimit.
