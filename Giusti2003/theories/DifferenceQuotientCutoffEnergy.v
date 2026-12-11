(** Giusti (2003), Proposition 10.1, pp. 350–351, and (10.8).
    The principal term obtained by testing with the difference of
    the squared cut-off equals the energy of the singly cut-off
    quotient minus the energy of the cut-off derivative term. *)
From mathcomp Require Import all_boot all_order all_algebra boolp functions reals ring.
From Federer Require Import Hom Bilinear SymmetricForms EllipticSystemForms EllipticSymbolOperator
  RealNormUP NormDifferentialUP NormDifferentialScalarProduct NormHigherCurveDerivativeUP.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope ring_scope.

Section CutoffDerivative.
Variables (R : realType) (X Y : lmodType R).
Variables (NX : X -> R) (NY : Y -> R).
Hypotheses (hNX : is_real_norm NX) (hNY : is_real_norm NY).
Local Notation NS := (fun t : R^o => `|t|).
Local Notation H := (Hom X Y).
Variable U : X -> Prop.
Variable zeta : X -> R^o.
Variable v : X -> Y.
Variable x : X.
Variable L : Hom X R^o.
Variable P : H.
Hypotheses (hz : has_norm_differential NX NS U zeta x L)
  (hv : has_norm_differential NX NY U v x P).

Local Notation Z := (hom_comp (@scalar_coefficient_linear_map R Y (v x)) L).

Lemma giusti_10_1_cutoff_differential :
  has_norm_differential NX NY U (fun y => zeta y*:v y) x (zeta x*:P+Z).
Proof.
have h := @norm_differential_scalar_product R X Y NX NY hNX hNY U zeta v x L P hz hv.
by rewrite /scalar_vector_product_linear_term addrC in h.
Qed.

Lemma giusti_10_1_squared_cutoff_differential :
  has_norm_differential NX NY U (fun y => (zeta y)^+2*:v y) x
    ((zeta x)^+2*:P+(2*zeta x)*:Z).
Proof.
have h := @norm_differential_scalar_product R X Y NX NY hNX hNY U zeta _ x L _
  hz giusti_10_1_cutoff_differential.
have e : (fun y => zeta y*:(zeta y*:v y)) = fun y => (zeta y)^+2*:v y.
  by apply: funext=> y; rewrite scalerA expr2.
rewrite e /scalar_vector_product_linear_term in h.
have eDiff : hom_comp (@scalar_coefficient_linear_map R Y (zeta x*:v x)) L+
    zeta x*:(zeta x*:P+Z) = (zeta x)^+2*:P+(2*zeta x)*:Z.
  have he : hom_comp (@scalar_coefficient_linear_map R Y (zeta x*:v x)) L = zeta x*:Z.
    apply: hom_ext=> y.
    rewrite hom_scaleE !hom_compE /scalar_coefficient_linear_map /= !scalerA.
    by rewrite mulrC.
  have ef : (2:R)*zeta x = zeta x+zeta x by ring.
  by rewrite he scalerDr scalerA expr2 addrCA -scalerDl ef.
by rewrite eDiff in h.
Qed.
End CutoffDerivative.

Section CutoffEnergy.
Variables (R : realType) (H : lmodType R).
Variable A : S_m H R^o 2.
Local Notation B := (elliptic_form_value A).

Theorem giusti_10_1_cutoff_energy_identity (c : R) (P Z : H) :
  B P (c^+2*:P+(2*c)*:Z) = B (c*:P+Z) (c*:P+Z)-B Z Z.
Proof.
have [h hs] := elliptic_form_symmetric_bilinear A.
rewrite !(bilDl h) !(bilDr h) !(bilZl h) !(bilZr h) !scalar_scaleE (hs Z P).
set p := B P P; set z := B P Z; set a := B Z Z.
ring.
Qed.
End CutoffEnergy.
