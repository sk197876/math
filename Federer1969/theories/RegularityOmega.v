(** Federer (1969), 5.2.15(9)–(10), p. 554: the maps Omega_s. For
    a linear functional F on Hom(R^m, R^(n-m)) the element of
    Hom(R^m, R^(n-m)) representing F through the inner product of
    1.7.9, p. 35, is the sum of F(E_q) E_q over the orthonormal basis
    of rank-one maps E_q. Omega_i(x) represents the functional of
    5.2.15(9); Omega_(s, i)(x) represents the functional of 5.2.15(10),
    recursively in s. The identities (9) and (10) hold by construction:
    (9) always, (10) whenever the maps y |-> <tau o sigma, A(y)> are of
    class 1 on U, which makes the right side of (10) linear in sigma. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals constructive_ereal topology ring.
From Federer Require Import Hom Bilinear GrassmannAbbreviations
  FiniteCoordinates EuclideanInnerProduct EuclideanHomInnerCharts
  EuclideanRankOneInner InnerProductUP InnerNorm InnerMetric
  HilbertFormCompactness ProductInner ScalarInnerProduct RealNormUP
  NormDifferentialUP NormDifferentialArithmetic NormRegularity
  SymmetricForms EllipticSystemForms CurrentMapDifferential
  RegularityStatement RegularityJetPartials RegularityQ2Data.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section RegularityPartialCombination.
Variables (R : realType) (m : nat) (W : lmodType R) (C : W -> W -> R).
Hypothesis hC : is_inner_product C.
Local Notation X := (R_n R m).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation GX := (inner_norm_real_norm hX).
Local Notation GW := (inner_norm_real_norm hC).
Local Notation Dp := (regularity_partial hC).

(** Source for [regularity_partial_combination]: Federer 3.1.11,
    p. 223, with 3.1.1, p. 209: the partial D_i is linear on the maps
    of class 1. *)
Lemma regularity_partial_combination (U : set X) (g1 g2 : X -> W) (c : R)
    (i : 'I_m) a :
  norm_class GX GW U g1 1 -> norm_class GX GW U g2 1 -> U a ->
  Dp U (fun y => c *: g1 y + g2 y) [:: i] a =
    c *: Dp U g1 [:: i] a + Dp U g2 [:: i] a.
Proof.
move=> hg1 hg2 ha.
have [L1 [hL1 hD1]] := regularity_partial_first_class (leqnn 1) hg1 ha.
have [L2 [hL2 hD2]] := regularity_partial_first_class (leqnn 1) hg2 ha.
have hL := norm_differential_add GW
  (norm_differential_scale GX GW c hL1) hL2.
by rewrite (regularity_partial_first i hL) hD1 hD2 hom_addE hom_scaleE.
Qed.
End RegularityPartialCombination.

Section RegularityOmega.
Variables (R : realType) (m k : nat).
Local Notation X := (R_n R m).
Local Notation Y := (R_n R k).
Local Notation H := (Hom X Y).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation hY := (@euclidean_inner_productP R k).
Local Notation hH := (@euclidean_hom_inner_productP R m k).
Local Notation hS := (scalar_inner_productP R).
Local Notation Q := (@euclidean_hom_inner_product R m k).
Local Notation GX := (inner_norm_real_norm hX).
Local Notation GSi := (inner_norm_real_norm hS).
Local Notation hXY := (product_inner_productP hX hY).
Local Notation hP := (product_inner_productP hXY hH).
Local Notation P := ((X * Y) * H)%type.
Local Notation D := (@current_map_differential R m k).
Local Notation I := ('I_m * 'I_k)%type.
Local Notation e := (@coordinate_basis R m).
Local Notation ey := (@coordinate_basis R k).
Local Notation E := (fun q : I => euclidean_rank_one_hom (e q.1) (ey q.2)).

(** Source for [regularity_riesz]: Federer 1.7.9, p. 35, the element
    of Hom(R^m, R^(n-m)) representing the linear functional F through
    the inner product; see [regularity_rieszE]. *)
Definition regularity_riesz (F : H -> R) : H :=
  regularity_hom_coefficients (fun q => F (E q)).

(** Source for [regularity_rieszE]: Federer 1.7.9, p. 35, the
    representation of a linear functional on Hom(R^m, R^(n-m)) by the
    inner product. *)
Lemma regularity_rieszE (F : H -> R) (sigma : H) :
  (forall (a : R) s t, F (a *: s + t) = a * F s + F t) ->
  Q (regularity_riesz F) sigma = F sigma.
Proof.
move=> hF.
have hF0 : F 0 = 0.
  have h := hF 1 0 0; rewrite scaler0 addr0 mul1r in h.
  by apply: (addrI (F 0)); rewrite addr0 -h.
have hFD s t : F (s + t) = F s + F t by have := hF 1 s t; rewrite scale1r mul1r.
have hFZ a s : F (a *: s) = a * F s.
  by have := hF a s 0; rewrite !addr0 hF0 addr0.
rewrite /regularity_riesz regularity_hom_coefficientsE.
rewrite [in RHS](regularity_hom_expansion sigma).
rewrite (big_morph F hFD hF0); apply: eq_bigr=> q _.
by rewrite hFZ mulrC.
Qed.

Variables (V : set P) (G : P -> R^o) (U : set X) (f : X -> Y)
  (A : X -> S_m H R^o 2).
Local Notation Ds := (regularity_partial hY U f).
Local Notation psi := (regularity_lift U f).

(** Source for [regularity_omega_first]: the right side of Federer
    5.2.15(9), p. 554, as a function of sigma. *)
Definition regularity_omega_first (i : 'I_m) (x : X) (sigma : H) : R :=
  regularity_first V G ((0, sigma (e i)), 0) (psi x) -
  regularity_second V G ((0, 0), sigma) ((e i, Ds [:: i] x), 0) (psi x).

(** Source for [regularity_omega_step]: the right side of Federer
    5.2.15(10), p. 554, as a function of sigma, with Om_s in place of
    Omega_s. *)
Definition regularity_omega_step (Om_s : X -> H) (s : seq 'I_m) (i : 'I_m)
    (x : X) (sigma : H) : R :=
  Q (regularity_partial hH U Om_s [:: i] x) sigma -
  regularity_partial hS U
    (fun y => (A y [tuple D U (Ds s) x; sigma] : R^o)) [:: i] x.

(** Source for [regularity_omega_rev]: the recursion of Federer
    5.2.15(9)–(10), p. 554, on the reversed sequence: the last entry
    of s is the head of the reversed sequence. *)
Fixpoint regularity_omega_rev (r : seq 'I_m) : X -> H :=
  match r with
  | [::] => fun _ => 0
  | i :: r' =>
    match r' with
    | [::] => fun x => regularity_riesz (regularity_omega_first i x)
    | _ :: _ => fun x => regularity_riesz
        (regularity_omega_step (regularity_omega_rev r') (rev r') i x)
    end
  end.

(** Source for [regularity_omega]: the maps Omega_s of Federer
    5.2.15(8)–(10), p. 554. *)
Definition regularity_omega (s : seq 'I_m) : X -> H :=
  regularity_omega_rev (rev s).

(** Source for [regularity_omega_first_linear]: Federer 3.1.11,
    p. 219: the right side of 5.2.15(9), p. 554, is linear in sigma. *)
Lemma regularity_omega_first_linear (i : 'I_m) x (a : R) (s t : H) :
  regularity_omega_first i x (a *: s + t) =
    a * regularity_omega_first i x s + regularity_omega_first i x t.
Proof.
rewrite /regularity_omega_first.
have h1 : ((0, (a *: s + t) (e i)), 0) =
    a *: ((0, s (e i)), 0) + ((0, t (e i)), 0) :> P.
  rewrite [RHS]/GRing.add /= /add_pair /=; congr (_, _); last first.
    by change ((0 : H) = a *: 0 + 0); rewrite scaler0 addr0.
  rewrite [RHS]/GRing.add /= /add_pair /=.
  by congr (_, _); rewrite scaler0 addr0.
have h2 : ((0, 0), a *: s + t) = a *: ((0, 0), s) + ((0, 0), t) :> P.
  rewrite [RHS]/GRing.add /= /add_pair /=; congr (_, _).
  by change ((0 : X * Y) = a *: 0 + 0); rewrite scaler0 addr0.
rewrite h1 h2 (regularity_first_linear V G (psi x)).
rewrite ((regularity_second_bilinear V G (psi x)).1).
by rewrite /GRing.scale /=; ring.
Qed.
(** Source for [regularity_form_slot_linear]: Federer 1.10.1,
    pp. 43–44: the value <tau o sigma, A(y)> is linear in sigma. *)
Lemma regularity_form_slot_linear (tau : H) (a : R) (s t : H) :
  (fun y => (A y [tuple tau; a *: s + t] : R^o)) =
    (fun y => a *: (A y [tuple tau; s] : R^o) + A y [tuple tau; t]).
Proof.
apply: funext=> y; have hb := (elliptic_form_symmetric_bilinear (A y)).1.
have := bilDr hb tau (a *: s) t; rewrite (bilZr hb).
by rewrite /elliptic_form_value.
Qed.

(** Source for [regularity_omega_step_linear]: Federer 3.1.11, p. 223,
    and 1.10.1, pp. 43–44: the right side of 5.2.15(10), p. 554, is
    linear in sigma when the maps y |-> <tau o sigma, A(y)> are of
    class 1 on U. *)
Lemma regularity_omega_step_linear (Om_s : X -> H) (s : seq 'I_m)
    (i : 'I_m) x (a : R) (sigma tau : H) :
  (forall tau' sigma', norm_class GX GSi U
    (fun y => (A y [tuple tau'; sigma'] : R^o)) 1) -> U x ->
  regularity_omega_step Om_s s i x (a *: sigma + tau) =
    a * regularity_omega_step Om_s s i x sigma +
    regularity_omega_step Om_s s i x tau.
Proof.
move=> hA hx; rewrite /regularity_omega_step regularity_form_slot_linear.
rewrite (regularity_partial_combination _ _ (hA _ _) (hA _ _) hx).
rewrite (bilDr (inner_bilinear hH)) (bilZr (inner_bilinear hH)).
by rewrite /GRing.scale /=; ring.
Qed.

(** Source for [regularity_omega_first_value]: Federer 5.2.15(9),
    p. 554. *)
Lemma regularity_omega_first_value (i : 'I_m) x (sigma : H) :
  Q (regularity_omega [:: i] x) sigma =
    regularity_first V G ((0, sigma (e i)), 0) (psi x) -
    regularity_second V G ((0, 0), sigma) ((e i, Ds [:: i] x), 0) (psi x).
Proof.
rewrite /regularity_omega /= regularity_rieszE //.
exact: regularity_omega_first_linear.
Qed.

(** Source for [regularity_omega_rcons]: Federer 5.2.15(10), p. 554,
    the recursion defining Omega_(s, i) from Omega_s. *)
Lemma regularity_omega_rcons (s : seq 'I_m) (i : 'I_m) x :
  (0 < size s)%N ->
  regularity_omega (rcons s i) x =
    regularity_riesz (regularity_omega_step (regularity_omega s) s i x).
Proof.
rewrite /regularity_omega rev_rcons -size_rev.
by case hr: (rev s)=> [|j r] //= _; rewrite -hr revK.
Qed.

(** Source for [regularity_omega_step_value]: Federer 5.2.15(10),
    p. 554. *)
Lemma regularity_omega_step_value (s : seq 'I_m) (i : 'I_m) x
    (sigma : H) :
  (0 < size s)%N -> U x ->
  (forall tau' sigma', norm_class GX GSi U
    (fun y => (A y [tuple tau'; sigma'] : R^o)) 1) ->
  Q (regularity_omega (rcons s i) x) sigma =
    Q (regularity_partial hH U (regularity_omega s) [:: i] x) sigma -
    regularity_partial hS U
      (fun y => (A y [tuple D U (Ds s) x; sigma] : R^o)) [:: i] x.
Proof.
move=> hs hx hA; rewrite regularity_omega_rcons // regularity_rieszE //.
by move=> a t u; exact: regularity_omega_step_linear.
Qed.
End RegularityOmega.
