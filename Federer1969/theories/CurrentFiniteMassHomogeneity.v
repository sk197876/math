(** Federer (1969), 4.1.32, p. 393: absorb
    signed common-cell coefficients without changing
    the exact mass sum. Finite-mass homogeneity
    follows from the already proved scale bound
    applied in both directions, using the reciprocal
    scalar. This introduces no new current norm
    or measure representation.  *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals constructive_ereal.
From Federer Require Import Hom RealNormUP NormDifferentialUP
  InnerNorm HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct
  CurrentSpaces CurrentMassSealed CurrentMassBasic CurrentMassFiniteAlgebra
  CurrentFiniteMassLinearBound CurrentFiniteMassNegation.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.

Section CurrentFiniteMassHomogeneity.
Variable R:realType.
Hypothesis h2:(1+1:R)!=0.
Variables n m:nat.
Variable U:set (R_n R n).
Hypothesis hU:forall x,U x->norm_domain_interior
  (inner_norm (@euclidean_inner_productP R n)) U x.
Local Notation C:=(@current_space R h2 n U hU m).
Local Notation M:=(@CurrentMass.value R h2 n m U hU).

(** Source for [current_finite_mass_homogeneous]:
    M(cT)=|c|M(T) for every original finite-mass
    current, supporting the signed cell coefficients
    and exact mass sum in 4.1.32, p. 393.
    The zero scalar and empty domain are retained;
    no integration representation is supplied as an
    extra hypothesis. *)
Theorem current_finite_mass_homogeneous (T:C) (c:R):
  (M T< +oo)%E->M (c*:T)=(`|c|%:E*M T)%E.
Proof.
move=>hFinite;case:(eqVneq c 0)=>[->|hc].
- by rewrite scale0r current_mass_zero normr0 mul0e.
- have[b [_ hMass]]:=@current_finite_mass_value R h2 n m U hU T hFinite.
  have hBound:(M T<=b%:E)%E by rewrite hMass.
  have hUpper:=@current_finite_mass_scale_bound R h2 n m U hU c T b hBound.
  have hScaledFinite:(M (c*:T)< +oo)%E:=le_lt_trans hUpper (ltry _).
  have[a [_ hScaledMass]]:=@current_finite_mass_value R h2 n m U hU (c*:T) hScaledFinite.
  have hForward:a<=`|c|*b by move:hUpper;rewrite hScaledMass lee_fin.
  have hRecovery:c^-1*:(c*:T)=T by rewrite scalerA mulVf // scale1r.
  have hScaledBound:(M (c*:T)<=a%:E)%E by rewrite hScaledMass.
  have hBackward:=@current_finite_mass_scale_bound R h2 n m U hU
    c^-1 (c*:T) a hScaledBound.
  have hcUnit:c \is a GRing.unit by rewrite unitfE.
  rewrite hRecovery hMass lee_fin (normrV hcUnit) in hBackward.
  have hAbsNonzero:`|c|!=0 by rewrite normr_eq0.
  have hLower:=ler_wpM2l (normr_ge0 c) hBackward.
  rewrite mulrA (mulfV hAbsNonzero) mul1r in hLower.
  have hEqual:a=`|c|*b by apply/eqP;rewrite eq_le hForward hLower.
  by rewrite hMass hScaledMass hEqual EFinM.
Qed.

(** Source for [current_finite_mass_negate]: reversing
    the orientation preserves the original finite
    mass, the scalar-minus-one case supporting
    4.1.32, p. 393. *)
Corollary current_finite_mass_negate (T:C):
  (M T< +oo)%E->M (-T)=M T.
Proof.
exact: (@current_finite_mass_negation R h2 n m U hU T).
Qed.
End CurrentFiniteMassHomogeneity.
