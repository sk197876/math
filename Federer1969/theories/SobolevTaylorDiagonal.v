(** Federer (1969), 5.2.4, p. 538, the Hilbert estimate for the
    Taylor term at an arbitrary point of the ball. *)
From mathcomp Require Import all_boot all_order all_algebra reals.
From Federer Require Import Hom InnerProductUP InnerNorm RealNormUP HilbertFormCompactness
  LinearBasis SymmetricForms SymmetricFormInner SymmetricFormHilbertBounds
  HomogeneousPolynomialFunctions PolynomialDiagonalNorm ContinuousMultilinearUP
  NormHigherDifferentialUP NormHigherDifferentialSymmetricForm.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.

(** Source for [sobolev_taylor_diagonal_bound]: the termwise estimate
    in Federer 5.2.4, p. 538, following the volume bound for
    powers of the radius. The polynomial norm comparison of 1.10.6
    gives the square root of the factorial in the denominator. The
    derivative's symmetric-form representative is tied to the
    exact differential graph. *)
Lemma sobolev_taylor_diagonal_bound (R : realType)
    (X Y : lmodType R) (B : X -> X -> R) (C : Y -> Y -> R)
    (hB : is_inner_product B) (hC : is_inner_product C)
    m (e : 'I_m -> X) (he : is_basis e)
    (Z : nat -> lmodType R)
    (ev : forall i, {ffun 'I_i -> X} -> Hom (Z i) Y)
    (ZN : forall i, Z i -> R)
    (hZ : forall i, is_continuous_multilinear_space (inner_norm hB) (inner_norm hC)
      (@ev i) (@ZN i))
    (A : X -> Prop) (f : X -> Y) i x (z : Z i) :
  has_norm_higher_differential (inner_norm hB) ev ZN A f i x z ->
  exists phi : S_m X Y i,
    (forall t, phi t = @ev i [ffun j => tnth t j] z) /\
    forall v : X,
      inner_norm hC (((i`!)%:R)^-1 *: @ev i [ffun _ : 'I_i => v] z) <=
      (Num.sqrt ((i`!)%:R : R))^-1 * (inner_norm hB v)^+i *
        symmetric_form_norm hB hC he i phi.
Proof.
move=> hD.
have [phi [hPhi _]] :=
  norm_higher_differential_symmetric_form_exists (inner_norm_real_norm hB)
    (inner_norm_real_norm hC) hZ hD.
exists phi; split=> // v.
have hTuple : [ffun j => tnth [tuple v | j<i] j] = [ffun _ : 'I_i => v].
  by apply/ffunP=> j; rewrite !ffunE tnth_mktuple.
have hVal := hPhi [tuple v | j<i].
rewrite hTuple in hVal.
rewrite -hVal -sform_polynomial_diagonal_value.
exact: symmetric_form_polynomial_hilbert_bound.
Qed.
