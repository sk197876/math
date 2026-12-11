(** Federer (1969), 4.2.2, p. 397 and 4.2.26, p. 431.
    The mass cost of passing from a finite cut to the
    ordinary admissible cubical image or chain. *)
From mathcomp Require Import all_boot all_order all_algebra boolp functions
  classical_sets reals constructive_ereal topology.
From Federer Require Import Hom RealNormUP NormDifferentialUP NormOpenDomainLaws
  InnerNorm GrassmannAbbreviations EuclideanInnerProduct CurrentDomain
  CurrentSpaces CurrentMassSealed NormalisedCurrentSealed CurrentSlicesUP
  CurrentIntegrationCriterion SummableRealFunctionUP
  MeasureDensity AdmissibleDeformationUP AdmissibleDeformationLimit
  AdmissibleDeformationImage AdmissibleDeformationPushforward
  AdmissibleDeformationPushforwardValue
  AdmissibleDeformationChainImage AdmissibleDeformationChainLimit
  AdmissibleDeformationChainValue AdmissibleDeformationSuperlevel
  NuDeformationCutoffIntegral.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section NuDeformationOrdinaryTailMass.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variable n : nat.
Local Notation X := (R_n R n).
Local Notation NX := (inner_norm (@euclidean_inner_productP R n)).
Local Notation Full := (fun _ : X => True).
Local Notation hFull := (fun (x : X) (_ : True) =>
  @norm_full_domain_interior R X NX x).
Local Notation C p := (@current_space R h2 n Full hFull p).
Local Notation massBase p := (@CurrentMass.value R h2 n p Full hFull).

(** Source for [nu_deformation_limit_cut_mass]: the mass limit
    in 4.2.2, p. 397 inherits the uniform annular estimate
    as the inner radius goes to zero. This supplies the cut
    error estimate in the deformation on p. 431. *)
Local Lemma nu_deformation_limit_cut_mass p
    (F : R -> C p) (L : C p) (r : R) (c : \bar R) :
  @is_admissible_limit R h2 n p Full hFull F L -> 0 < r ->
  (forall s, 0 < s -> s <= r -> (massBase p (F s - F r) <= c)%E) ->
  (massBase p (L - F r) <= c)%E.
Proof.
move=> hL hr hBound.
have hL' : @is_admissible_limit R h2 n p Full hFull
    (fun s => F s - F r) (L - F r).
  move=> e he; have [d [hd hde]] := hL _ he.
  exists d; split=> // s hs hsd.
  have -> : L - F r - (F s - F r) = L - F s.
    by rewrite opprB !addrA subrK.
  exact: hde.
apply: (admissible_limit_mass_bound hL' hr) => s hs hsr.
exact: hBound hs (ltW hsr).
Qed.

Variable u : X -> R.
Hypothesis hu : is_admissible_weight u.
Variable f g : X -> X.
Hypothesis hf : is_admissible_function u f.
Hypothesis hg : is_admissible_function u g.
Variable p : nat.
Variable T : C p.
Hypothesis hT : is_admissible_current u T.
Local Notation hDeg := (admissible_current_degree hT).
Local Notation hRep := hDeg.1.1.1.
Local Notation UT := (current_domain R n Full).
Local Notation mu := (@NormalisedCurrent.measure R h2 n p Full hFull T hRep).
Local Notation U r := (@current_slice_strict_superlevel R n Full u r).
Local Notation A r := (U 0 `&` ~` U r).
Local Notation Cut r := (@nu_deformation_superlevel_cut R h2 n u hu p T hRep r).
Local Notation image := (@admissible_image R h2 n n u hu f hf p).
Local Notation chain := (@admissible_chain_image R h2 n n u hu f g hf hg p).
Local Notation push := (@admissible_pushforward R h2 n n u hu f hf p T hT).
Local Notation step := (@admissible_deformation_chain R h2 n n u hu f g hf hg
  p T hT).
Local Notation weight z := (admissible_weight_power u p (set_val z)).

(** Source for [nu_deformation_admissible_push_tail_mass]:
    the ordinary image differs from the finite cut by at
    most the weighted mass of the excluded positive
    sublevel, by 4.2.2, p. 397, used in 4.2.26, p. 431. *)
Lemma nu_deformation_admissible_push_tail_mass r :
  0 < r ->
  (massBase p (push - image (Cut r)) <=
    measure_with_density mu (real_total_integrand (fun z : UT => weight z))
      (A r))%E.
Proof.
move=> hr.
have [hLim _ _] := @admissible_degree_pushforward_limit R h2 n n
  u hu f hf p T hDeg.
apply: (nu_deformation_limit_cut_mass hLim hr) => s hs hsr.
exact: (@admissible_image_difference R h2 n n u hu f hf p T hDeg
  s r hs hsr).
Qed.

(** Source for [nu_deformation_admissible_step_tail_mass]:
    the ordinary affine homotopy differs from the finite
    cut by at most the weighted mass of the excluded
    positive sublevel, by 4.2.2, p. 397, for p. 431. *)
Lemma nu_deformation_admissible_step_tail_mass r :
  0 < r ->
  (massBase p.+1 (step - chain (Cut r)) <=
    measure_with_density mu (real_total_integrand (fun z : UT =>
      (NX (g (set_val z) - f (set_val z)) * weight z)%R)) (A r))%E.
Proof.
move=> hr.
have [hLim _ _] := @admissible_degree_deformation_chain_limit R h2 n n
  u hu f g hf hg p T hDeg.
apply: (nu_deformation_limit_cut_mass hLim hr) => s hs hsr.
exact: (@admissible_chain_image_difference R h2 n n u hu f g hf hg
  p T hDeg s r hs hsr).
Qed.
End NuDeformationOrdinaryTailMass.
