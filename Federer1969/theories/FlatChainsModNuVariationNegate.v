(** Federer (1969), 4.2.26, p. 428: the inequalities "||X - X'||^nu <=
    ||X||^nu + ||X'||^nu" and "||X - X'||^nu <= ||X - T||^nu + ||T -
    X'||^nu" use ||-Y||^nu = ||Y||^nu.  This file proves ||-P|| = ||P||
    for currents representable by integration (4.1.5, 4.1.7;
    [nu_current_variation_negate]), M^nu(-T) = M^nu(T)
    ([nu_mass_negate]), that -R_i is an approximating sequence of -T, and
    the equality of the weak limits ([nu_weak_variation_measure_negate]). *)
From HB Require Import structures.
From mathcomp Require Import all_boot all_order all_algebra boolp
  functions classical_sets reals constructive_ereal topology num_normedtype
  normedtype ereal lra ring.
From Federer Require Import Hom RealMetricBackground RealNormUP NormMetric
  NormDifferentialUP InnerNorm HilbertFormCompactness GrassmannAbbreviations
  EuclideanInnerProduct NormBoundedLinearTopology LipschitzUP SmoothCompactSet
  CurrentDomain CurrentDomainGeometry SubtypeCompactHausdorff
  IsotropyGroupTopology CurrentSpaces CurrentSupportGeometry CurrentMassSealed
  CurrentMassBasic CurrentIntegrationCriterion NormalisedCurrentSealed
  CurrentMassRepresentation CurrentOpenRestriction CurrentVariationSubadditive
  CurrentSupportMapTopology CurrentSliceCutoffIntegral CurrentSliceFlatLength
  DistributionIntegrationRepresentationUP
  NormalisedDistributionRepresentationUP RectifiableCurrentApproximationUP
  RectifiableCurrentBasic RectifiableCurrentNegate IntegralCurrentClassesUP
  IntegralCurrentInclusions IntegralCurrentNegate FlatChainsModNuSize
  FlatChainsModNuMass FlatChainsModNuBoundaryApprox
  FlatChainsModNuWeakVariation FlatChainsModNuVariationMeasure.
From Federer Require Import MeasureUP MeasureBasic RadonMeasureUP.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section NuVariationNegate.
Variable R:realType.
Hypothesis h2:(1+1:R)!=0.
Variable n:nat.
Local Notation X:=(R_n R n).
Local Notation NX:=(inner_norm (@euclidean_inner_productP R n)).
Local Notation hNX:=(inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation XT:=(real_norm_metric_space hNX).
Variable U:set X.
Hypothesis hU:forall x,U x->norm_domain_interior NX U x.
Variable nu:nat.
Local Notation UT:=(current_domain R n U).
Local Notation Index:=(smooth_compact_set hNX U).
Local Notation C p:=(@current_space R h2 n U hU p).
Local Notation M p T:=(@CurrentMass.value R h2 n p U hU T).
Local Notation reprC p T:=
  (@is_integration_representable_current R h2 n p U hU T).
Local Notation RectIn E p T:=
  (@is_rectifiable_current_supported_in R h2 n p U hU E T).
Local Notation Fnu E p T:=(@nu_flat_size R h2 n U hU E nu p T).
Local Notation Mnu p T:=(@nu_mass R h2 n U hU nu p T).
Local Notation mu p Y hY:=(@NormalisedCurrent.measure R h2 n p U hU Y hY).

(** Source for [nu_current_variation_negate]: Federer 4.1.5, p. 349,
    "||S||(f) = sup{S(phi): phi in D(U, Y) and ||phi|| <= f}", used in
    4.2.26, p. 428; supporting lemma: ||-P|| = ||P||.  Proof detail: on
    open V, ||P||(V) = M(P restricted V) and the restriction is linear
    (4.1.7); both measures are Radon (outer regular). *)
Lemma nu_current_variation_negate m (P:C m) (hP:reprC m P)
    (hN:reprC m (-P)):
  mu m (-P) hN=mu m P hP.
Proof.
have hmN:=distribution_representation_measure
  (normalised_distribution_representation_laws
    (@NormalisedCurrent.laws R h2 n m U hU (-P) hN)).
have hrN:=distribution_representation_radon
  (normalised_distribution_representation_laws
    (@NormalisedCurrent.laws R h2 n m U hU (-P) hN)).
have hmP:=distribution_representation_measure
  (normalised_distribution_representation_laws
    (@NormalisedCurrent.laws R h2 n m U hU P hP)).
have hrP:=distribution_representation_radon
  (normalised_distribution_representation_laws
    (@NormalisedCurrent.laws R h2 n m U hU P hP)).
have hopen (V:set UT):open V->mu m (-P) hN V=mu m P hP V.
  move=>hV.
  have hUo:@open XT U:=@current_slice_cutoff_domain_open R n U hU.
  pose W:=set_val @` V.
  have hWo:@open XT W:=open_subspace_open_image hUo hV.
  have hW:forall x,W x->norm_domain_interior NX W x.
    move=>x hx; apply/(@norm_domain_interior_neighbourhood R X NX hNX W x).
    rewrite openE in hWo; exact: (hWo x hx).
  have hWU:W `<=` U by move=>_ [y _ <-]; exact: set_valP.
  have hVW:V=[set x:UT|W (set_val x)].
    apply/seteqP; split=>[x hx|x [y hy hyx]]; first by exists x.
    suff ->:x=y by [].
    by apply: val_inj; exact: (esym hyx).
  rewrite hVW -!(current_variation_open_restriction_mass hW hWU).
  have ->:@current_open_restriction R h2 n m W U hW hU hWU (-P)=
      -@current_open_restriction R h2 n m W U hW hU hWU P.
    exact: (linearN (hom_as_linear
      (@current_open_restriction R h2 n m W U hW hU hWU)) P).
  exact: current_mass_negate.
apply: funext=>A; apply/eqP; rewrite eq_le; apply/andP; split.
  apply: (radon_outer_greatest hrP)=>V hV hAV.
  by rewrite -hopen //; exact: (measure_mono hmN hAV).
apply: (radon_outer_greatest hrN)=>V hV hAV.
by rewrite hopen //; exact: (measure_mono hmP hAV).
Qed.

(** Source for [nu_mass_negate]: Federer 4.2.26, p. 426, definition of
    M^nu, used on p. 428; supporting lemma: M^nu(-T) = M^nu(T), since
    R in R_(m,K)(U) iff -R is, F^nu_K is even and M(-R) = M(R). *)
Lemma nu_mass_negate m (T:C m):Mnu m (-T)=Mnu m T.
Proof.
have h (Y:C m) t:nu_mass_condition nu Y t->nu_mass_condition nu (-Y) t.
  move=>hY e he; have [E [Q [hQ [hF hM]]]]:=hY e he.
  exists E, (-Q); split; first exact: rectifiable_current_negate.
  by rewrite -opprD nu_flat_size_opp current_mass_negate.
rewrite /nu_mass; congr ereal_inf; apply/seteqP; split=>t ht.
  by have:=h _ _ ht; rewrite opprK.
exact: h.
Qed.

(** Source for [nu_approximating_negate]: Federer 4.2.26, p. 426,
    approximating sequences, used on p. 428; supporting lemma: if R_i is
    an approximating sequence of T, then -R_i is one of -T. *)
Lemma nu_approximating_negate (K:Index) m (T:C m) (Rs:nat->C m):
  nu_approximating_sequence nu K T Rs->
  nu_approximating_sequence nu K (-T) (fun i=>-Rs i).
Proof.
move=>[hI [[B hB] [hF [hM hm]]]].
split; first by move=>i; exact: integral_current_negate_supported.
split.
  by exists B=>N; under eq_bigr do rewrite -opprD nu_flat_size_opp; exact: hB.
split; first by move=>e he; have [N hN]:=hF e he; exists N=>i hi;
  rewrite -opprD nu_flat_size_opp; exact: hN.
split; first by move=>e he; have [N hN]:=hM e he; exists N=>i hi;
  rewrite current_mass_negate nu_mass_negate; exact: hN.
by move=>t; rewrite nu_mass_negate=>ht; have [N hN]:=hm t ht; exists N=>i hi;
  rewrite current_mass_negate; exact: hN.
Qed.

(** Source for [nu_weak_variation_measure_negate]: Federer 4.2.26,
    p. 428, "||X - X'||^nu <= [||X||^nu + ||X'||^nu]"; supporting lemma:
    the Daniell integrals of R_i and -R_i coincide, hence ||-T||^nu =
    ||T||^nu (as limits and as measures). *)
Lemma nu_weak_variation_measure_negate m (Rs:nat->C m)
    (hRr:forall i,reprC m (Rs i)) (hN:forall i,reprC m (-Rs i)):
  nu_weak_variation_limit (Rs:=fun i=>-Rs i) hN=nu_weak_variation_limit hRr/\
  nu_weak_variation_measure (Rs:=fun i=>-Rs i) hN=
    nu_weak_variation_measure hRr.
Proof.
have hD i f:nu_variation_daniell (Rs:=fun i=>-Rs i) hN i f=
    nu_variation_daniell hRr i f.
  rewrite /nu_variation_daniell.
  move:(nu_variation_measure (Rs:=fun i=>-Rs i) hN i)
    (nu_variation_radon (Rs:=fun i=>-Rs i) hN i).
  move:(nu_variation_measure hRr i) (nu_variation_radon hRr i).
  rewrite (nu_current_variation_negate (hRr i) (hN i))=>hm hr hm' hr'.
  by rewrite (Prop_irrelevance hm hm') (Prop_irrelevance hr hr').
have e:nu_weak_variation_limit (Rs:=fun i=>-Rs i) hN=
    nu_weak_variation_limit hRr.
  apply: funext=>f; rewrite /nu_weak_variation_limit; congr xget.
  apply/seteqP; split=>l hl e' he'; have [N hN']:=hl e' he'; exists N=>i hi;
    by have:=hN' i hi; rewrite /= hD.
split=>//; by rewrite /nu_weak_variation_measure e.
Qed.

End NuVariationNegate.
