(** Federer (1969), 4.1.28, pp. 385--386:
    the density terms have the same
    approximate tangent and therefore lie
    on one simple line. Normalize one
    nonzero term, then use 1.6.1,
    p. 24, to obtain signed scalar
    coefficients. Their absolute values are
    the original positive integer lengths. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals.
From Federer Require Import ModuleQuotient RealNormUP GrassmannAbbreviations EuclideanInnerProduct
  ExteriorGrading ExteriorNorm AssociatedSubspace SimpleProportionality
  CurrentCoefficientNorms CurrentSimpleVectorEuclideanNorm CurrentSimpleMassNormalisation
  VitaliNonmeasurableSet RectifiableChartIntegerCoefficient.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

(** Source for [current_simple_integer_common_line]:
    the finite signed-integer line argument
    for eta in 4.1.28, p. 386.
    Equality of the original associated
    subspaces must come from the preceding
    carrier-tangent proof. The norm and
    exterior algebra are the existing
    public ones; zero terms are allowed. *)
Theorem current_simple_integer_common_line (R : realType)
    (h2 : (1+1 : R) != 0) n m
    (u : nat -> exterior_power (R_n R n) m) (P : set (R_n R n)) j :
  u j != 0 ->
  (forall i, u i != 0 -> simple (u i) /\
    (exists q : nat, @exterior_norm R h2 (R_n R n) (@euclidean_inner_product R n)
      (@euclidean_inner_productP R n) m (u i) = q%:R) /\
    [set z | FedererSimple.T (u i) z] = P) ->
  exists tau : exterior_power (R_n R n) m, exists a : nat -> R,
    simple tau /\ @current_vector_mass R h2 n m tau = 1 /\
    (forall i, u i = a i *: tau) /\
    (forall i, @real_integers R (a i)).
Proof.
move=> hJ hTerms.
pose N := @current_vector_mass R h2 n m.
pose hN := @current_vector_mass_real_norm R h2 n m.
have [hSimpleJ [_ hPlaneJ]] := hTerms j hJ.
have hPositive : 0 < N (u j) by rewrite (real_norm_positive hN.1 hN.2).
pose tau := (N (u j))^-1 *: u j.
have [hSimpleTau hPlaneTau] := @current_simple_mass_normalisation R h2 n m
  (u j) hSimpleJ hPositive.
have hInverse : 0 < (N (u j))^-1 by rewrite invr_gt0.
have hUnit : N tau = 1.
  rewrite /tau /N (real_seminorm_scale hN.1) (ger0_norm (ltW hInverse)).
  exact: mulVf (lt0r_neq0 hPositive).
have hTauNonzero : tau != 0.
  apply/eqP=> hZero.
  have hZeroNorm : N tau = 0 by rewrite hZero; exact: real_seminorm_zero hN.1.
  have hFalse := oner_neq0 R.
  by rewrite -hUnit hZeroNorm eqxx in hFalse.
change ([set z | FedererSimple.T tau z]=[set z | FedererSimple.T (u j) z]) in hPlaneTau.
have hCoefficients i : exists c : R, u i = c *: tau /\ @real_integers R c.
  case: (eqVneq (u i) 0) => [hZero | hNonzero].
  - exists 0; split; first by rewrite hZero scale0r.
    by exists 0%Z; rewrite mulr0z.
  - have [hSimpleI [[q hNormI] hPlaneI]] := hTerms i hNonzero.
    have hSame : forall z, FedererSimple.T (u i) z <-> FedererSimple.T tau z.
      move=> z.
      change ([set w | FedererSimple.T (u i) w] z <->
        [set w | FedererSimple.T tau w] z).
      by rewrite hPlaneTau hPlaneI hPlaneJ.
    have [c [_ hLine]] := (@simple_associated_equal R h2 (R_n R n) m
      (u i) tau hNonzero hTauNonzero hSimpleTau).1 hSame.
    exists c; split; first exact hLine.
    have hMass := @current_simple_vector_euclidean_norm R h2 n m (u i)
      (fun _ => hSimpleI).
    have hAbsolute : `|c| = q%:R.
      transitivity (`|c| * N tau); first by rewrite hUnit mulr1.
      transitivity (N (u i)); last exact (eq_trans hMass hNormI).
      rewrite hLine; exact (esym (real_seminorm_scale hN.1 c tau)).
    exact: real_natural_absolute_integer hAbsolute.
have [a hA] := choice hCoefficients.
exists tau,a; split; first exact hSimpleTau.
split; first exact hUnit.
split=> i; [exact: (hA i).1 | exact: (hA i).2].
Qed.
