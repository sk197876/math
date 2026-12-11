(** Federer (1969), 4.5.8, p. 481: the setting of the theorem.  For an
    n-current S on R^{n+1} we define the three variation measures

      ||S restricted DY_1 ^ ... ^ DY_n ^ Y_{n+1}||,
      ||S restricted DY_{n+1}||,     ||(dS) restricted Y_{n+1}||

    and their images under p, and the hypothesis "the p_# images of the
    measures ... are Radon measures over R^n".  The variation measure
    ||P|| of a current P is that of 4.1.7, p. 358, when P is
    representable by integration; it is set to 0 otherwise (for S in
    N^loc_n(R^{n+1}) all three currents are representable, see
    normal_top_lower_represented and its companions).  For n = 0 the
    currents S restricted DY_1 and (dS) restricted Y_1 have dimension
    -1, hence vanish (Federer's convention, 4.1.7); their measures are
    then 0.  Supporting file. *)
From mathcomp Require Import all_boot all_order all_algebra boolp functions
  classical_sets reals constructive_ereal topology.
From Federer Require Import Hom RealNormUP NormMetric NormDifferentialUP
  NormOpenDomainLaws InnerNorm InnerMetric HilbertFormCompactness
  GrassmannAbbreviations EuclideanInnerProduct AlternatingForms
  CurrentCoefficientNorms CurrentDomain CurrentSpaces CurrentContraction
  CurrentBoundary CurrentDegreeTransport CurrentIntegrationCriterion
  NormalisedCurrentSealed CurrentRepresentableSmoothProducts
  NormalCurrentsUP MeasurePushforward RadonMeasureUP NormalTopCutoff
  NormalTopSlab NormalTopSlabForm NormalTopForms.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section NormalTopStatement.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variable n : nat.
Local Notation NY := (inner_norm (@euclidean_inner_productP R n)).
Local Notation hNY := (inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation YT := (real_norm_metric_space hNY).
Local Notation hU := (@normal_top_whole_interior R n).
Local Notation UT := (current_domain R (n + 1) setT).
Local Notation C m := (@current_space R h2 (n + 1) setT hU m).
Local Notation rep m :=
  (@is_integration_representable_current R h2 (n + 1) m setT hU).
Local Notation var m P hP :=
  (@NormalisedCurrent.measure R h2 (n + 1) m setT hU P hP).

(** Source for [normal_top_variation]: the variation measure ||P|| of
    a current P representable by integration, Federer 4.1.7, p. 358,
    as used for the three measures of 4.5.8, p. 481; 0 if P is not
    representable.  Definition. *)
Definition normal_top_variation m (P : C m) : set UT -> \bar R :=
  if pselect (rep m P) is left hP then var m P hP else fun _ => 0%E.

(** Source for [normal_top_variation_represented]: ||P|| is the
    variation measure of 4.1.7, p. 358, for P representable by
    integration (Federer 4.5.8, p. 481).  Supporting lemma. *)
Lemma normal_top_variation_represented m (P : C m) (hP : rep m P) :
  normal_top_variation P = var m P hP.
Proof.
rewrite /normal_top_variation; case: pselect => [hQ|//].
by rewrite (Prop_irrelevance hQ hP).
Qed.

(** Source for [normal_top_image]: the image p_# mu of a measure mu
    over R^{n+1} under p(y) = (y_1,...,y_n), Federer 4.5.8, p. 481
    (images of measures, 2.1.2, p. 54).  Definition. *)
Definition normal_top_image (mu : set UT -> \bar R) : set YT -> \bar R :=
  measure_pushforward
    (fun x : UT => (@normal_top_projection R n (set_val x) : YT)) mu.

(** Source for [normal_top_lower_current]: the 0-current S restricted
    DY_1 ^ ... ^ DY_n ^ Y_{n+1} for S in D_n(R^{n+1}), Federer 4.5.8,
    p. 481 (contraction of 4.1.7, p. 355; the degree n is written
    n + 0).  Definition. *)
Definition normal_top_lower_current (S : C n) : C 0 :=
  @current_contraction R h2 (n + 1) n 0 setT hU (normal_top_lower_form h2 n)
    (@current_degree_transport R h2 (n + 1) setT hU n (n + 0)
      (esym (addn0 n)) S).

(** Source for [normal_top_last_variation]: ||S restricted DY_{n+1}||
    for S in D_n(R^{n+1}), Federer 4.5.8, p. 481; for n = 0 the
    current S restricted DY_1 has dimension -1 and the measure is 0.
    Definition. *)
Definition normal_top_last_variation (S : C n) : set UT -> \bar R :=
  (match n as d return C d -> set UT -> \bar R with
   | 0 => fun _ _ => 0%E
   | d.+1 => fun S => normal_top_variation
       (@current_contraction R h2 (n + 1) 1 d setT hU
         (normal_top_last_form h2 n) S)
   end) S.

(** Source for [normal_top_boundary_variation]: ||(dS) restricted
    Y_{n+1}|| for S in D_n(R^{n+1}), Federer 4.5.8, p. 481; for n = 0,
    dS = 0 (4.1.7, p. 356) and the measure is 0.  Definition. *)
Definition normal_top_boundary_variation (S : C n) : set UT -> \bar R :=
  (match n as d return C d -> set UT -> \bar R with
   | 0 => fun _ _ => 0%E
   | d.+1 => fun S => normal_top_variation
       (@current_contraction R h2 (n + 1) 0 d setT hU
         (normal_top_height_form h2 n)
         (@current_boundary R h2 (n + 1) d setT hU S))
   end) S.

(** Source for [normal_top_radon_hypotheses]: "the p_# images of the
    measures ||S restricted DY_1 ^ ... ^ DY_n ^ Y_{n+1}||, ||S
    restricted DY_{n+1}||, ||(dS) restricted Y_{n+1}|| are Radon
    measures over R^n", Federer 4.5.8, p. 481.  Definition (the
    hypothesis of the theorem besides S in N^loc_n(R^{n+1})). *)
Definition normal_top_radon_hypotheses (S : C n) : Prop :=
  [/\ is_radon_measure
        (normal_top_image (normal_top_variation (normal_top_lower_current S))),
      is_radon_measure (normal_top_image (normal_top_last_variation S)) &
      is_radon_measure (normal_top_image (normal_top_boundary_variation S))].

(** Source for [normal_top_transport_represented]: the identification
    of the degrees n and n + 0 preserves representability by
    integration (4.1.7, p. 358), used in Federer 4.5.8, p. 481.
    Supporting lemma. *)
Lemma normal_top_transport_represented m q (h : m = q) (T : C m) :
  rep m T -> rep q (@current_degree_transport R h2 (n + 1) setT hU m q h T).
Proof. by case: q / h. Qed.

(** Source for [normal_top_lower_represented]: S restricted DY_1 ^ ...
    ^ DY_n ^ Y_{n+1} is representable by integration whenever S is,
    Federer 4.1.7, p. 358, as used in 4.5.8, p. 481.  Supporting
    lemma. *)
Lemma normal_top_lower_represented (S : C n) :
  rep n S -> rep 0 (normal_top_lower_current S).
Proof.
move=> hS; apply: current_contraction_represented.
exact: normal_top_transport_represented.
Qed.

End NormalTopStatement.
