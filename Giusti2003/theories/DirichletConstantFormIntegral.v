(** Giusti (2003), section 10.2, equation (10.32).
    The coefficient form on the scalar quadratic quotients
    is the actual signed integral of the elliptic energy. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal ring.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct EuclideanRankOneInner FiniteCoordinates
  InnerProductUP InnerNorm Hom EllipticSystemForms EllipticSymbolOperator EllipticIntegrationByParts SymmetricForms
  MeasureUP MeasureIntegralUP MeasureIntegralGraphEquivalence SummableRealFunctionUP SummableRealArithmetic
  EllipticFiniteTestIntegrals LinearSubspaceRepresentationUP SubspaceCarrier ModuleQuotient.
From Giusti2003 Require Import SquareIntegrablePairing SquareIntegrableQuotient SquareIntegrableFields DirichletGradientAssembly.
From Giusti2003 Require Import DirichletCoordinateBilinearForm.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope ring_scope.

Section DirichletConstantFormIntegral.
Variables (R : realType) (m k : nat).
Local Notation X := (R_n R m).
Local Notation Y := (R_n R k).
Local Notation H := (Hom X Y).
Local Notation e := (@coordinate_basis R m).
Local Notation v := (@coordinate_basis R k).
Local Notation I := [the finType of ('I_m * 'I_k)%type].
Local Notation rank := (@euclidean_rank_one_hom R m k).
Variable A : S_m H R^o 2.
Local Notation a := (elliptic_form_value A).
Local Notation coeff ij kl := (elliptic_coefficient A ij.1 ij.2 kl.1 kl.2).

Lemma giusti_10_32_constant_coefficient_symmetric (i j : I) : coeff i j=coeff j i.
Proof. exact: (elliptic_form_symmetric_bilinear A).2. Qed.

Theorem giusti_10_32_constant_form_coordinates (L M : H) :
  a L M = \sum_(i : I) \sum_(j : I) coeff i j * L (e i.1) i.2 * M (e j.1) j.2.
Proof.
have hb := (elliptic_form_symmetric_bilinear A).1.
have h1 : a L M = \sum_(i < m) \sum_(j < m) \sum_(b < k) \sum_(d < k)
    elliptic_coefficient A i b j d * (L (e i) b*M (e j) d).
  rewrite {1}(@hom_rank_one_sum R m k L) {1}(@hom_rank_one_sum R m k M).
  rewrite (bilinear_suml hb); apply: eq_bigr=> i _.
  rewrite (bilinear_sumr hb); apply: eq_bigr=> j _.
  exact: rank_one_coefficient_expansion.
have h2 : (\sum_(i : I) \sum_(j : I) coeff i j * L (e i.1) i.2 * M (e j.1) j.2) =
    \sum_(i < m) \sum_(b < k) \sum_(j < m) \sum_(d < k)
      elliptic_coefficient A i b j d * (L (e i) b*M (e j) d).
  rewrite [in RHS]pair_bigA.
  apply: eq_bigr=> -[i b] _ /=; rewrite [in RHS]pair_bigA.
  by apply: eq_bigr=> -[j d] _ /=; rewrite mulrA.
rewrite h1 h2; apply: eq_bigr=> i _.
exact: exchange_big.
Qed.

Variable E : choiceType.
Variable mu : set E -> \bar R.
Hypothesis hm : is_measure mu.
Local Notation F := (GRing.Lmodule.clone R (E -> R^o) _).
Local Notation S := (@giusti_ltwo_subspace R E mu hm).
Local Notation V := (subspace_space S).
Local Notation vf := (@subspace_val R F S).
Local Notation Q := (@module_quotient R V (@giusti_ltwo_null_subspace R E mu hm)).
Local Notation Bq := (@giusti_ltwo_quotient_pairing R E mu hm).
Local Notation P := (@giusti_ltwo_field_projection R E I mu hm).
Local Notation form := (@giusti_10_32_coordinate_bilinear_form R Q I Bq (fun i j => coeff i j)).
Local Notation build f x := (@giusti_10_61_assemble_gradient R m k (fun i j => vf (f (i,j)) x)).
Local Notation It f a := (is_measure_integral mu (real_total_integrand f) a%:E).

Theorem giusti_10_32_constant_form_integral (f g : {ffun I -> V}) :
  It (fun x => a (build f x) (build g x)) (form (P f) (P g)).
Proof.
rewrite /form /giusti_10_32_coordinate_bilinear_form.
under eq_bigr do under eq_bigr do rewrite /giusti_ltwo_field_projection !ffunE giusti_ltwo_quotient_pairingE.
have hI : It (fun x => \sum_(i : I) \sum_(j : I) coeff i j*(vf (f i) x*vf (g j) x))
    (\sum_(i : I) \sum_(j : I) coeff i j*(@giusti_ltwo_pairing R E mu hm (f i) (g j))).
  apply: (@elliptic_finite_test_integrals_sum R E mu hm I)=> i.
  apply: (@elliptic_finite_test_integrals_sum R E mu hm I)=> j.
  exact: (@real_total_integral_scale R E mu hm _ _ (coeff i j)
    (@giusti_ltwo_pairing_integral R E mu hm (f i) (g j)).1).
apply: (measure_integral_graph_equivalent _ hI)=> x z.
rewrite !real_total_integrand_graph giusti_10_32_constant_form_coordinates.
suff -> : (\sum_(i : I) \sum_(j : I) coeff i j * build f x (e i.1) i.2 * build g x (e j.1) j.2) =
    (\sum_(i : I) \sum_(j : I) coeff i j*(vf (f i) x*vf (g j) x)) by [].
apply: eq_bigr=> -[i l] _; apply: eq_bigr=> -[j z0] _.
by rewrite !giusti_10_61_assembled_gradientE mulrA.
Qed.
End DirichletConstantFormIntegral.
