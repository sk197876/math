(** Giusti (2003), section 10.4, equation (10.62), p. 370.
    The gradient norm bound from the Dirichlet variational
    equation is the actual quadratic integral estimate. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct EuclideanHomInnerCharts
  FiniteCoordinates InnerNorm InnerProductUP Hom
  MeasureUP MeasureIntegralUP SummableRealFunctionUP
  SubspaceCarrier ModuleQuotient ClassOneWeakHarmonic.
From Giusti2003 Require Import SquareIntegrablePairing SquareIntegrableQuotient
  SquareIntegrableFields FiniteHilbertProduct.
From Giusti2003 Require Import DirichletGradientAssembly.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section DirichletPhysicalEnergy.
Variables (R : realType) (E : choiceType) (m k : nat).
Local Notation X := (R_n R m).
Local Notation Y := (R_n R k).
Local Notation hY := (@euclidean_inner_productP R k).
Local Notation hH := (@euclidean_hom_inner_productP R m k).
Local Notation e := (@coordinate_basis R m).
Local Notation I := [the finType of ('I_m * 'I_k)%type].
Local Notation J := [the finType of 'I_k].
Variable mu : set E -> \bar R.
Hypothesis hm : is_measure mu.
Local Notation F := (GRing.Lmodule.clone R (E -> R^o) _).
Local Notation S := (@giusti_ltwo_subspace R E mu hm).
Local Notation V := (subspace_space S).
Local Notation valF := (@subspace_val R F S).
Local Notation Q := (@module_quotient R V (@giusti_ltwo_null_subspace R E mu hm)).
Local Notation Bq := (@giusti_ltwo_quotient_pairing R E mu hm).
Local Notation hq := (@giusti_ltwo_quotient_inner_product R E mu hm).
Local Notation hP A := (@giusti_product_inner_product R Q A Bq hq).
Local Notation proj A := (@giusti_ltwo_field_projection R E A mu hm).
Local Notation NP A u := (inner_norm (hP A) (proj A u)).
Local Notation Int f a := (is_measure_integral mu (real_total_integrand f) a%:E).
Variables (g : {ffun J -> V}) (Du : {ffun I -> V}).
Local Notation field := (fun x : E => ([ffun j => valF (g j) x] : Y)).
Local Notation grad := (fun x : E => @giusti_10_61_assemble_gradient R m k (fun i j => valF (Du (i,j)) x)).

Theorem giusti_10_62_dirichlet_physical_energy (rho : R) :
  0 <= rho -> NP I Du <= rho*NP J g ->
  exists a b : R, Int (fun x => (inner_norm hH (grad x))^+2) a /\
    Int (fun x => (inner_norm hY (field x))^+2) b /\ a <= rho^+2*b.
Proof.
move=> hR hBound.
exists ((NP I Du)^+2), ((NP J g)^+2); split.
- have eNorm : (fun x => (inner_norm hH (grad x))^+2) = fun x => \sum_(ij : I) (valF (Du ij) x)^+2.
    apply: funext=> x; rewrite elliptic_hom_norm_square pair_bigA.
    by apply: eq_bigr=> -[i j] _; rewrite giusti_10_61_assembled_gradientE.
  rewrite eNorm.
  exact: (@giusti_ltwo_field_norm_integral R E I mu hm Du).
split.
- have eNorm : (fun x => (inner_norm hY (field x))^+2) = fun x => \sum_(j : J) (valF (g j) x)^+2.
    apply: funext=> x; rewrite inner_norm_sqr /euclidean_inner_product.
    by apply: eq_bigr=> j _; rewrite ffunE expr2.
  rewrite eNorm.
  exact: (@giusti_ltwo_field_norm_integral R E J mu hm g).
have hu := inner_norm_nonnegative (hP I) (proj I Du).
have hg := inner_norm_nonnegative (hP J) (proj J g).
by rewrite -exprMn (ler_sqr hu (mulr_ge0 hR hg)).
Qed.
End DirichletPhysicalEnergy.
