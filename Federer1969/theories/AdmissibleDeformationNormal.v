(** Federer (1969), 4.2.2, p. 398: "We note that f_{#u}T is in N_m(R^k)
    and H_u(f,g)T is in N_{m+1}(R^k)."  Both are flat chains with
      M(f_{#u}T) <= ||T||(u^-m) < oo,
      M[H_u(f,g)T] <= ||T||(|g - f| u^-m) < oo,
    the second integral being finite because |g - f| is bounded on
    spt T cap {u > 0}.  Their boundaries have finite mass by the
    boundary equation d(f_{#u}T) = f_{#u}(dT) (m > 0) and the homotopy
    formula d[H_u(f,g)T] = g_{#u}T - f_{#u}T - H_u(f,g)(dT) (m > 0),
    d[H_u(f,g)T] = g_{#u}T - f_{#u}T (m = 0).  A flat current of finite
    mass with boundary of finite mass is normal (4.1.7). *)
From mathcomp Require Import all_boot all_order all_algebra boolp functions
  classical_sets reals constructive_ereal topology.
From Federer Require Import Hom RealMetricBackground RealNormUP NormMetric
  NormDifferentialUP InnerNorm HilbertFormCompactness GrassmannAbbreviations
  EuclideanInnerProduct NormOpenDomainLaws CurrentDomain CurrentSpaces
  CurrentBoundary CurrentIntegrationCriterion NormalisedCurrentSealed
  CurrentMassSealed NormalCurrentsUP FlatCurrentsUP CurrentSliceFlatLength
  AdmissibleDeformationUP AdmissibleDeformationLimit
  AdmissibleDeformationPushforwardValue AdmissibleDeformationChainLimit
  AdmissibleDeformationChainValue AdmissibleDeformationBoundary
  AdmissibleDeformationCurrentFacts AdmissibleDeformationNormalCriterion
  AdmissibleDeformationHomotopy.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section AdmissibleDeformationNormal.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variables n k : nat.
Local Notation X := (R_n R n).
Local Notation Y := (R_n R k).
Local Notation NX := (inner_norm (@euclidean_inner_productP R n)).
Local Notation NY := (inner_norm (@euclidean_inner_productP R k)).
Local Notation Full := (fun _ : X => True).
Local Notation hFull :=
  (fun (x : X) (_ : True) => norm_full_domain_interior NX x).
Local Notation FullY := (fun _ : Y => True).
Local Notation hFullY :=
  (fun (y : Y) (_ : True) => norm_full_domain_interior NY y).
Local Notation C := (fun p => @current_space R h2 n Full hFull p).
Local Notation D := (fun p => @current_space R h2 k FullY hFullY p).
Local Notation MY := (fun p => @CurrentMass.value R h2 k p FullY hFullY).
Variable u : X -> R.
Hypothesis hu : is_admissible_weight u.
Variables f g : X -> Y.
Hypothesis hf : is_admissible_function u f.
Hypothesis hg : is_admissible_function u g.

(** Source for [admissible_normal_mass_sub]: the difference of two
    currents of finite mass has finite mass, Federer 4.1.7, p. 358,
    used in 4.2.2, p. 398. *)
Let admissible_normal_mass_sub p (A B : D p) :
  (MY p A < +oo)%E -> (MY p B < +oo)%E -> (MY p (A - B)%R < +oo)%E.
Proof.
move=> hA hB.
apply: le_lt_trans (admissible_mass_triangle _ _) _.
by rewrite current_mass_negate lte_add_pinfty.
Qed.

(** Source for [admissible_degree_pushforward_finite]:
    M(e_{#u}T) <= ||T||(u^-m) < oo for every u admissible map e,
    Federer 4.2.2, p. 397. *)
Lemma admissible_degree_pushforward_finite (e : X -> Y)
    (he : is_admissible_function u e) m (T : C m)
    (hT : is_admissible_degree_current u T) :
  (MY m (admissible_degree_pushforward hu he hT) < +oo)%E.
Proof.
have [_ _ hMass] := @admissible_degree_pushforward_limit R h2 n k u hu e he
  m T hT.
by apply: le_lt_trans hMass _; exact: (hT.2 hT.1.1.1).2.
Qed.

(** Source for [admissible_degree_deformation_chain_finite]:
    M[H_u(f,g)T] <= ||T||(|g - f| u^-m) < oo, the integral being finite
    because sup{|g(x) - f(x)| : x in spt T, u(x) > 0} < oo; Federer
    4.2.2, pp. 397-398. *)
Lemma admissible_degree_deformation_chain_finite m (T : C m)
    (hT : is_admissible_degree_current u T) :
  (MY (1 + m)%N (admissible_degree_deformation_chain hu hf hg hT) < +oo)%E.
Proof.
have [_ _ hMass] := @admissible_degree_deformation_chain_limit R h2 n k u hu
  f g hf hg m T hT.
have [c hc] := admissible_chain_ball hf hg hT.
apply: le_lt_trans hMass _.
rewrite -(@admissible_chain_density_total R h2 n k u f g m T hT).
exact: (admissible_chain_density_finite hu hT hc).
Qed.

(** Source for [admissible_pushforward_normal]: f_{#u}T is in
    N_m(R^k) for an m dimensional u admissible current T, Federer
    4.2.2, p. 398. *)
Theorem admissible_pushforward_normal m (T : C m)
    (hA : is_admissible_current u T) :
  @is_normal_current R h2 k FullY hFullY m (admissible_pushforward hu hf hA).
Proof.
have [_ hFlat _] := @admissible_degree_pushforward_limit R h2 n k u hu f hf
  m T (admissible_current_degree hA).
have hFin := admissible_degree_pushforward_finite hf
  (admissible_current_degree hA).
case: m T hA hFlat hFin=> [|j] T hA hFlat hFin.
  exact: admissible_flat_normal_zero.
apply: admissible_flat_normal_succ=> //.
rewrite (@admissible_pushforward_boundary R h2 n k j u hu f hf T
  (admissible_current_degree hA) hA.2 hA).
by have := admissible_degree_pushforward_finite hf hA.2.
Qed.

(** Source for [admissible_deformation_chain_normal]: H_u(f,g)T is in
    N_{m+1}(R^k) for an m dimensional u admissible current T, Federer
    4.2.2, p. 398. *)
Theorem admissible_deformation_chain_normal m (T : C m)
    (hA : is_admissible_current u T) :
  @is_normal_current R h2 k FullY hFullY (1 + m)%N
    (admissible_deformation_chain hu hf hg hA).
Proof.
have [_ hFlat _] := @admissible_degree_deformation_chain_limit R h2 n k u hu
  f g hf hg m T (admissible_current_degree hA).
have hFin := admissible_degree_deformation_chain_finite
  (admissible_current_degree hA).
have hG := admissible_degree_pushforward_finite hg
  (admissible_current_degree hA).
have hF := admissible_degree_pushforward_finite hf
  (admissible_current_degree hA).
rewrite /admissible_deformation_chain.
case: m T hA hFlat hFin hG hF=> [|j] T hA hFlat hFin hG hF.
  apply: (@admissible_flat_normal_succ R h2 k FullY hFullY 0%N)=> //.
  rewrite -(admissible_degree_homotopy_formula_zero hu hf hg).
  exact: admissible_normal_mass_sub.
apply: (@admissible_flat_normal_succ R h2 k FullY hFullY j.+1)=> //.
have hH := admissible_degree_homotopy_formula hu hf hg
  (admissible_current_degree hA) hA.2.
have -> : @current_boundary R h2 k j.+1 FullY hFullY
    (admissible_degree_deformation_chain hu hf hg
      (admissible_current_degree hA)) =
  admissible_degree_pushforward hu hg (admissible_current_degree hA) -
  admissible_degree_pushforward hu hf (admissible_current_degree hA) -
  admissible_degree_deformation_chain hu hf hg hA.2.
  by rewrite hH addrK.
apply: admissible_normal_mass_sub; first exact: admissible_normal_mass_sub.
exact: admissible_degree_deformation_chain_finite.
Qed.
End AdmissibleDeformationNormal.
